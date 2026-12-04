module

public import OriginalClaim

@[expose] public section

open scoped Manifold ContDiff
open Set Filter Topology

namespace MOTori

abbrev Coord (n : ℕ) := Fin n → ℂ

theorem chartVector {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold 𝓘(ℂ, Coord n) ω M]
    (w : M → Coord n → Coord n)
    (hw : ∀ x, AnalyticOnNhd ℂ (w x) (chartAt (Coord n) x).target)
    (hchange : ∀ x y p, p ∈ (chartAt (Coord n) x).source →
      p ∈ (chartAt (Coord n) y).source →
      fderiv ℂ (chartAt (Coord n) y ∘ (chartAt (Coord n) x).symm)
        (chartAt (Coord n) x p) (w x (chartAt (Coord n) x p)) =
        w y (chartAt (Coord n) y p)) :
    ContMDiff 𝓘(ℂ, Coord n) (𝓘(ℂ, Coord n).prod 𝓘(ℂ, Coord n)) ω
      (fun p => (⟨p, w p (chartAt (Coord n) p p)⟩ :
        TangentBundle 𝓘(ℂ, Coord n) M)) := by

  intro p
  let s : (q : M) → TangentSpace 𝓘(ℂ, Coord n) q := fun q =>
    w q (chartAt (Coord n) q q)
  exact (Bundle.contMDiffAt_section (s := s) p).2 (by
    change ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω
      (fun q => (trivializationAt (Coord n) (TangentSpace 𝓘(ℂ, Coord n)) p
        (⟨q, s q⟩ : TangentBundle 𝓘(ℂ, Coord n) M)).2) p
    have hp := mem_chart_source (Coord n) p
    have ha := (hw p _ ((chartAt (Coord n) p).map_source hp)).contDiffAt (n := ω)
    have h := ha.contMDiffAt.comp p (contMDiffAt_extChartAt
      (I := 𝓘(ℂ, Coord n)) (n := ω) (x := p))
    apply h.congr_of_eventuallyEq
    filter_upwards [(chartAt (Coord n) p).open_source.mem_nhds hp] with q hq
    rw [TangentBundle.trivializationAt_apply]
    change (fderivWithin ℂ
      (↑((chartAt (Coord n) p).extend 𝓘(ℂ, Coord n)) ∘
        ↑((chartAt (Coord n) q).extend 𝓘(ℂ, Coord n)).symm)
      (Set.range (𝓘(ℂ, Coord n))) (((chartAt (Coord n) q).extend 𝓘(ℂ, Coord n)) q))
         (w q (chartAt (Coord n) q q)) = w p ((extChartAt 𝓘(ℂ, Coord n) p) q)
    simpa [fderivWithin_univ] using
      hchange q p q (mem_chart_source (Coord n) q) hq)

theorem assemble {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold 𝓘(ℂ, Coord n) ω M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
    (a : OMA.S_mo_230655.HasHolomorphicVolumeForm n M)
    (w : M → Coord n → Coord n)
    (hw : ∀ x, AnalyticOnNhd ℂ (w x) (chartAt (Coord n) x).target)
    (hchange : ∀ x y p, p ∈ (chartAt (Coord n) x).source →
      p ∈ (chartAt (Coord n) y).source →
      fderiv ℂ (chartAt (Coord n) y ∘ (chartAt (Coord n) x).symm)
        (chartAt (Coord n) x p) (w x (chartAt (Coord n) x p)) =
        w y (chartAt (Coord n) y p))
    (hne : ∃ p, w p (chartAt (Coord n) p p) ≠ 0)
    (hz : ∃ p, w p (chartAt (Coord n) p p) = 0) :
    @OMA.S_mo_230655.claim :=
  ⟨M, n, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, a, _, chartVector w hw hchange, hne, hz⟩

abbrev Plane := ℂ × ℂ

abbrev Affine := {p : Plane // p.2 ^ 2 = p.1 ^ 7 - 1}

theorem closedAffine : IsClosed {p : Plane | p.2 ^ 2 = p.1 ^ 7 - 1} :=
  isClosed_eq (continuous_snd.pow 2) ((continuous_fst.pow 7).sub continuous_const)

abbrev Base := OnePoint Affine

abbrev NearInfinity := {p : Plane // p.2 ^ 2 = p.1 - p.1 ^ 8}

noncomputable def invertAffine (p : Affine) (hp : p.1.1 ≠ 0) : NearInfinity :=
  ⟨(p.1.1⁻¹, p.1.2 / p.1.1 ^ 4), by
    change (p.1.2 / p.1.1 ^ 4) ^ 2 = p.1.1⁻¹ - p.1.1⁻¹ ^ 8
    field_simp
    linear_combination p.property⟩

noncomputable def invertInfinity (p : NearInfinity) (hp : p.1.1 ≠ 0) : Affine :=
  ⟨(p.1.1⁻¹, p.1.2 / p.1.1 ^ 4), by
    change (p.1.2 / p.1.1 ^ 4) ^ 2 = p.1.1⁻¹ ^ 7 - 1
    field_simp
    linear_combination p.property⟩

theorem invertAffine_inv (p : Affine) (hp : p.1.1 ≠ 0) :
    invertInfinity (invertAffine p hp) (inv_ne_zero hp) = p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [invertInfinity, invertAffine]
  · change (p.1.2 / p.1.1 ^ 4) / (p.1.1⁻¹) ^ 4 = p.1.2
    field_simp

theorem invertInfinity_inv (p : NearInfinity) (hp : p.1.1 ≠ 0) :
    invertAffine (invertInfinity p hp) (inv_ne_zero hp) = p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [invertInfinity, invertAffine]
  · change (p.1.2 / p.1.1 ^ 4) / (p.1.1⁻¹) ^ 4 = p.1.2
    field_simp

def infinityPoint : NearInfinity := ⟨(0, 0), by norm_num⟩

theorem infinityPoint_unique (p : NearInfinity) (h : p.1.1 = 0) : p = infinityPoint := by
  have hp := p.property
  rw [h] at hp
  have hy : p.1.2 = 0 := by
    simpa [pow_two] using hp
  exact Subtype.ext (Prod.ext h hy)

abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Torus4 := (Circle1 × Circle1) × (Circle1 × Circle1)

instance circlePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem circleLift_open : IsOpenMap (fun x : ℝ => (x : Circle1)) :=
  QuotientAddGroup.isOpenMap_coe

theorem circleLift_continuous : Continuous (fun x : ℝ => (x : Circle1)) :=
  QuotientAddGroup.continuous_mk

theorem circleLift_injOn (c : ℝ) :
    Set.InjOn (fun x : ℝ => (x : Circle1)) (Metric.ball c (1 / 2)) := by
  intro x hx y hy hxy
  have hh : ((↑(x - y)) : Circle1) = 0 := by
    change (x : Circle1) = (y : Circle1) at hxy
    change QuotientAddGroup.mk (x - y) = 0
    rw [QuotientAddGroup.mk_sub, hxy, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 hh
  have hlt : |x - y| < 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hx hy
    calc
      |x - y| = |(x - c) + -(y - c)| := by congr 1 <;> ring
      _ ≤ |x - c| + |-(y - c)| := abs_add_le _ _
      _ < 1 := by rw [abs_neg]; linarith
  have hk' : (k : ℝ) = x - y := by simpa [zsmul_eq_mul] using hk
  have hk0 : k = 0 := by
    by_contra hn
    have hh : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    linarith [hk' ▸ hh]
  rw [hk0, Int.cast_zero] at hk'
  exact sub_eq_zero.mp hk'.symm

noncomputable def openLocalOfInjOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] (f : X → Y) (hc : Continuous f) (ho : IsOpenMap f)
    (u : Set X) (hu : IsOpen u) (hi : Set.InjOn f u) : OpenPartialHomeomorph X Y := by
  classical
  let g : Y → X := fun y => if hy : y ∈ f '' u then hy.choose else Classical.choice inferInstance
  have hg (y : Y) (hy : y ∈ f '' u) : g y ∈ u ∧ f (g y) = y := by
    change (if h : y ∈ f '' u then h.choose else Classical.choice inferInstance) ∈ u ∧
      f (if h : y ∈ f '' u then h.choose else Classical.choice inferInstance) = y
    rw [dif_pos hy]
    exact hy.choose_spec
  exact OpenPartialHomeomorph.ofContinuousOpen
    { toFun := f
      invFun := g
      source := u
      target := f '' u
      map_source' := fun x hx => mem_image_of_mem f hx
      map_target' := fun y hy => (hg y hy).1
      left_inv' := fun x hx =>
        hi (hg _ (mem_image_of_mem f hx)).1 hx (hg _ (mem_image_of_mem f hx)).2
      right_inv' := fun y hy => (hg y hy).2 } hc.continuousOn ho hu

noncomputable def circleWindow (x : ℝ) : OpenPartialHomeomorph ℝ Circle1 :=
  openLocalOfInjOn (fun t : ℝ => (t : Circle1)) circleLift_continuous circleLift_open
    (Metric.ball x (1 / 2)) Metric.isOpen_ball (circleLift_injOn x)

theorem circleWindow_source (x : ℝ) : x ∈ (circleWindow x).source :=
  Metric.mem_ball_self (by norm_num)

noncomputable def twist (z : ℂ) (p : Plane) : Plane :=
  (p.1 + z * star p.2, p.2 - z * star p.1)

noncomputable def twistDen (z : ℂ) : ℂ := 1 + z * star z

theorem twistDen_ne (z : ℂ) : twistDen z ≠ 0 := by
  change 1 + z * (starRingEnd ℂ) z ≠ 0
  rw [Complex.mul_conj]
  have h : (0 : ℝ) < 1 + Complex.normSq z := by
    linarith [Complex.normSq_nonneg z]
  exact_mod_cast h.ne'

noncomputable def untwist (z : ℂ) (p : Plane) : Plane :=
  ((p.1 - z * star p.2) / twistDen z, (p.2 + z * star p.1) / twistDen z)

theorem untwist_twist (z : ℂ) (p : Plane) : untwist z (twist z p) = p := by
  ext <;> simp only [twist, untwist, star_add, star_sub, star_mul, star_star] <;>
    (field_simp [twistDen_ne]; unfold twistDen; ring)

theorem twist_untwist (z : ℂ) (p : Plane) : twist z (untwist z p) = p := by
  have hstar : star (twistDen z) = twistDen z := by
    simp [twistDen, star_add, star_mul]
  apply Prod.ext
  · change (p.1 - z * star p.2) / twistDen z +
      z * star ((p.2 + z * star p.1) / twistDen z) = p.1
    rw [star_div₀, hstar, star_add, star_mul, star_star]
    field_simp [twistDen_ne]
    unfold twistDen
    ring
  · change (p.2 + z * star p.1) / twistDen z -
      z * star ((p.1 - z * star p.2) / twistDen z) = p.2
    rw [star_div₀, hstar, star_sub, star_mul, star_star]
    field_simp [twistDen_ne]
    unfold twistDen
    ring

noncomputable def twistInfinity (s : ℂ) (p : Plane) : Plane :=
  (s * p.1 + star p.2, s * p.2 - star p.1)

theorem twistInfinity_inv (z : ℂ) (hz : z ≠ 0) (p : Plane) :
    twistInfinity z⁻¹ p = z⁻¹ • twist z p := by
  apply Prod.ext
  · change z⁻¹ * p.1 + star p.2 = z⁻¹ * (p.1 + z * star p.2)
    field_simp
  · change z⁻¹ * p.2 - star p.1 = z⁻¹ * (p.2 - z * star p.1)
    field_simp

theorem analytic_twist_translate (p : Plane) :
    AnalyticOnNhd ℂ (fun z : ℂ => twist z p) univ := by
  intro z hz
  exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
    (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))

theorem analytic_twistInfinity_translate (p : Plane) :
    AnalyticOnNhd ℂ (fun z : ℂ => twistInfinity z p) univ := by
  intro z hz
  exact ((analyticAt_id.mul analyticAt_const).add analyticAt_const).prod
    ((analyticAt_id.mul analyticAt_const).sub analyticAt_const)

instance affineProper : ProperSpace Affine := ProperSpace.of_isClosed closedAffine

abbrev Candidate := Base × Torus4

theorem analyticWindow (f : ℂ → ℂ) (z : ℂ)
    (hf : ∀ a, AnalyticAt ℂ f a) (hz : deriv f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ (e : ℂ → ℂ) = f ∧
      AnalyticOnNhd ℂ e.symm e.target ∧ (∀ a ∈ e.source, deriv f a ≠ 0) := by
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz)
  have heq : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ (deriv f z) := by
    ext
    simp [L, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
  have hs : HasStrictFDerivAt f (L : ℂ →L[ℂ] ℂ) z := by
    rw [heq]
    exact (hf z).hasStrictDerivAt.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph f
  have he : (e : ℂ → ℂ) = f := hs.toOpenPartialHomeomorph_coe
  have hopen : IsOpen {a : ℂ | deriv f a ≠ 0} :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun a => (hf a).deriv.continuousAt)
  let E := e.restr {a : ℂ | deriv f a ≠ 0}
  have hE : (E : ℂ → ℂ) = f := he
  refine ⟨E, ?_, hE, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hopen.interior_eq]
    exact ⟨hs.mem_toOpenPartialHomeomorph_source, hz⟩
  · apply DifferentiableOn.analyticOnNhd _ E.open_target
    intro w hw
    have hW := E.map_target hw
    rw [OpenPartialHomeomorph.restr_source, hopen.interior_eq] at hW
    have hd := (hf (E.symm w)).hasStrictDerivAt.hasDerivAt
    rw [← hE] at hd
    exact (E.hasDerivAt_symm hw hW.2 hd).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [OpenPartialHomeomorph.restr_source, hopen.interior_eq] at ha
    exact ha.2

abbrev GraphCurve (f g : ℂ → ℂ) := {p : Plane // g p.2 = f p.1}

noncomputable def graphWindow {f g : ℂ → ℂ} (p₀ : GraphCurve f g)
    (hf : Continuous f) (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = g) :
    OpenPartialHomeomorph (GraphCurve f g) ℂ := by
  classical
  let s : Set (GraphCurve f g) := {p | p.1.2 ∈ e.source}
  let t : Set ℂ := f ⁻¹' e.target
  have hex (z : ℂ) (hz : z ∈ t) : g (e.symm (f z)) = f z := by
    rw [← he]
    exact e.right_inv hz
  let gInv : ℂ → GraphCurve f g := fun z =>
    if hz : z ∈ t then ⟨(z, e.symm (f z)), hex z hz⟩ else p₀
  refine {
    toPartialEquiv := {
      toFun := fun p => p.1.1
      invFun := gInv
      source := s
      target := t
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_ }
    open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
    open_target := e.open_target.preimage hf
    continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := ?_ }
  · intro p hp
    change f p.1.1 ∈ e.target
    have eqn : e p.1.2 = f p.1.1 := (congrFun he _).trans p.property
    rw [← eqn]
    exact e.map_source hp
  · intro z hz
    dsimp [gInv, s]
    rw [dif_pos hz]
    exact e.map_target hz
  · intro p hp
    have hq : p.1.1 ∈ t := by
      change f p.1.1 ∈ e.target
      have eqn : e p.1.2 = f p.1.1 := (congrFun he _).trans p.property
      rw [← eqn]
      exact e.map_source hp
    dsimp [gInv]
    rw [dif_pos hq]
    apply Subtype.ext
    change (p.1.1, e.symm (f p.1.1)) = p.1
    have eqn : e p.1.2 = f p.1.1 := (congrFun he _).trans p.property
    rw [← eqn, e.left_inv hp]
  · intro z hz
    dsimp [gInv]
    rw [dif_pos hz]
  · rw [continuousOn_iff_continuous_domRestrict]
    have h' : Continuous (fun z : t => e.symm (f z.1)) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (e.continuousOn_symm.comp hf.continuousOn (fun _ hz => hz)))
    have hh := (continuous_subtype_val.prodMk h').subtype_mk
      (p := fun p : Plane => g p.2 = f p.1) (fun z => hex z.1 z.2)
    have heq : t.domRestrict gInv = fun z : t =>
        (⟨(z.1, e.symm (f z.1)), hex z.1 z.2⟩ : GraphCurve f g) := by
      funext z
      apply Subtype.ext
      change (gInv z.1 : Plane) = (z.1, e.symm (f z.1))
      dsimp [gInv]
      rw [dif_pos z.2]
    rw [heq]
    exact hh

theorem graphLocal {f g : ℂ → ℂ} (p : GraphCurve f g)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hd : deriv g p.1.2 ≠ 0) :
    ∃ c : OpenPartialHomeomorph (GraphCurve f g) ℂ,
      p ∈ c.source ∧ (∀ q, c q = q.1.1) ∧
        AnalyticOnNhd ℂ (fun z => (c.symm z).1) c.target ∧
        (∀ q ∈ c.source, deriv g q.1.2 ≠ 0) := by
  classical
  obtain ⟨e, he, hef, hea, her⟩ := analyticWindow g p.1.2 hg hd
  let hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  let c := graphWindow p hc e hef
  refine ⟨c, he, fun q => rfl, ?_, ?_⟩
  · intro z hz
    change f z ∈ e.target at hz
    have ha := analyticAt_id.prod ((hea (f z) hz).comp (hf z))
    apply ha.congr
    have ho : IsOpen (f ⁻¹' e.target) := e.open_target.preimage hc
    filter_upwards [ho.mem_nhds hz] with w hw
    change (w, e.symm (f w)) = ((if hw' : w ∈ f ⁻¹' e.target then
      (⟨(w, e.symm (f w)), by rw [← hef]; exact e.right_inv hw'⟩ : GraphCurve f g)
      else p) : GraphCurve f g).1
    rw [dif_pos hw]
  · intro q hq
    exact her q.1.2 hq

theorem compactGraphDisk (f : ℂ → ℂ) (hf : Continuous f) (R : ℝ) :
    IsCompact {p : GraphCurve f (fun y => y ^ 2) | ‖p.1.1‖ ≤ R} := by
  let s : Set Plane := {p | p.2 ^ 2 = f p.1 ∧ ‖p.1‖ ≤ R}
  have hc : IsClosed s :=
    (isClosed_eq (continuous_snd.pow 2) (hf.comp continuous_fst)).inter
      (isClosed_le continuous_fst.norm continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  have hb : Bornology.IsBounded s := by
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := max R (max C 1))).subset ?_
    intro p hp
    change p.2 ^ 2 = f p.1 ∧ ‖p.1‖ ≤ R at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨hp.2.trans (le_max_left _ _), ?_⟩
    have hu : ‖p.2‖ ^ 2 ≤ C := by
      rw [← norm_pow, hp.1]
      exact hC p.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2)
    have hpos : 1 ≤ max C 1 := le_max_right _ _
    have hzero := norm_nonneg p.2
    have hs : C ≤ max C 1 := le_max_left _ _
    exact (show ‖p.2‖ ≤ max C 1 by nlinarith).trans (le_max_right _ _)
  have he : Subtype.val '' {p : GraphCurve f (fun y => y ^ 2) | ‖p.1.1‖ ≤ R} = s := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · exact fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩
  have hk := Metric.isCompact_of_isClosed_isBounded hc hb
  rw [← he] at hk
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hk

noncomputable def infinityIncl (q : NearInfinity) : Base :=
  if h : q.1.1 = 0 then OnePoint.infty else OnePoint.some (invertInfinity q h)

theorem infinityIncl_inj : Function.Injective infinityIncl := by
  intro p q hpq
  by_cases hp : p.1.1 = 0 <;> by_cases hq : q.1.1 = 0
  · exact (infinityPoint_unique p hp).trans (infinityPoint_unique q hq).symm
  · simp [infinityIncl, hp, hq] at hpq
  · simp [infinityIncl, hp, hq] at hpq
  · simp only [infinityIncl, dif_neg hp, dif_neg hq] at hpq
    have he := OnePoint.coe_injective hpq
    have hp' : (invertInfinity p hp).1.1 ≠ 0 := inv_ne_zero hp
    have hq' : (invertInfinity q hq).1.1 ≠ 0 := inv_ne_zero hq
    calc
      p = invertAffine (invertInfinity p hp) hp' := (invertInfinity_inv p hp).symm
      _ = invertAffine (invertInfinity q hq) hq' := by congr
      _ = q := invertInfinity_inv q hq

theorem infinityIncl_cont : Continuous infinityIncl := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.1.1 = 0
  · rw [continuousAt_def]
    intro s hs
    have hs' : s ∈ 𝓝 (OnePoint.infty : Base) := by simpa [infinityIncl, hq] using hs
    obtain ⟨u, hus, huo, hinfty⟩ := mem_nhds_iff.mp hs'
    obtain ⟨hc, hk⟩ := (OnePoint.isOpen_iff_of_mem hinfty).mp huo
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
      (continuous_fst.comp continuous_subtype_val).continuousOn
    let D : ℝ := max C 1 + 1
    have hD : 0 < D := by dsimp [D]; linarith [le_max_right C (1 : ℝ)]
    have hCD : C < D := by dsimp [D]; linarith [le_max_left C (1 : ℝ)]
    have hu : {p : NearInfinity | ‖p.1.1‖ < D⁻¹} ∈ 𝓝 q := by
      apply (isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).mem_nhds
      change ‖q.1.1‖ < D⁻¹
      rw [hq, norm_zero]
      exact inv_pos.mpr hD
    filter_upwards [hu] with p hp
    apply hus
    by_cases hz : p.1.1 = 0
    · simpa [infinityIncl, hz] using hinfty
    · rw [infinityIncl, dif_neg hz]
      by_contra hp'
      have hbound := hC (invertInfinity p hz) hp'
      change ‖p.1.1⁻¹‖ ≤ C at hbound
      rw [norm_inv] at hbound
      have hlt : D < ‖p.1.1‖⁻¹ := by
        have hp0 : 0 < ‖p.1.1‖ := norm_pos_iff.mpr hz
        simpa using (inv_lt_inv₀ (inv_pos.mpr hD) hp0).mpr hp
      linarith
  · let f : NearInfinity → Plane := fun p => (p.1.1⁻¹, p.1.2 / p.1.1 ^ 4)
    have h₁ : ContinuousAt (fun p : NearInfinity => p.1.1) q :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have h₂ : ContinuousAt (fun p : NearInfinity => p.1.2) q :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have hf : ContinuousAt f q := h₁.inv₀ hq |>.prodMk (h₂.div (h₁.pow 4) (pow_ne_zero _ hq))
    let g : NearInfinity → Affine := fun p =>
      if hp : p.1.1 = 0 then invertInfinity q hq else invertInfinity p hp
    have hg : ContinuousAt g q := by
      apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
      apply hf.congr
      filter_upwards [h₁.eventually_ne hq] with p hp
      simp [g, f, dif_neg hp, invertInfinity]
    apply (OnePoint.continuous_coe.continuousAt.comp hg).congr
    filter_upwards [h₁.eventually_ne hq] with p hp
    simp [g, infinityIncl, dif_neg hp]

def chartsFrom {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ p, p ∈ (c p).source) :
    ChartedSpace E M where
  atlas := range c
  chartAt := c
  mem_chart_source := hc
  chart_mem_atlas := fun p => mem_range_self p

theorem regularCharts {n : ℕ} {M : Type} [TopologicalSpace M]
    (c : M → OpenPartialHomeomorph M (Coord n)) (hc : ∀ p, p ∈ (c p).source)
    (ht : ∀ p q, AnalyticOnNhd ℂ (c q ∘ (c p).symm) ((c p).symm.trans (c q)).source) :
    letI := chartsFrom c hc
    IsManifold 𝓘(ℂ, Coord n) ω M := by
  letI := chartsFrom c hc
  haveI : HasGroupoid M (contDiffGroupoid ω 𝓘(ℂ, Coord n)) := by
    constructor
    intro e e' he he'
    change e ∈ range c at he
    change e' ∈ range c at he'
    obtain ⟨p, rfl⟩ := he
    obtain ⟨q, rfl⟩ := he'
    change ContDiffOn ℂ ω (id ∘ (c q ∘ (c p).symm) ∘ id)
        (id ⁻¹' ((c p).symm.trans (c q)).source ∩ range id) ∧
      ContDiffOn ℂ ω (id ∘ (c p ∘ (c q).symm) ∘ id)
        (id ⁻¹' ((c q).symm.trans (c p)).source ∩ range id)
    simpa only [Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ] using
      And.intro ((ht p q).contDiffOn (((c p).symm.trans (c q)).open_source.uniqueDiffOn) (n := ω))
        ((ht q p).contDiffOn (((c q).symm.trans (c p)).open_source.uniqueDiffOn) (n := ω))
  exact IsManifold.mk' _ _ _

noncomputable def triangularOverlap (f s b c : ℂ → ℂ) (z : Coord 3) : Coord 3 :=
  ![f (z 0), s (z 0) * z 1 + b (z 0), s (z 0) * z 2 + c (z 0)]

noncomputable def vertical (d : ℂ) : Coord 3 := ![0, d, 0]

theorem triangularOverlap_analytic (f s b c : ℂ → ℂ) (z : Coord 3)
    (hf : AnalyticAt ℂ f (z 0)) (hs : AnalyticAt ℂ s (z 0))
    (hb : AnalyticAt ℂ b (z 0)) (hc : AnalyticAt ℂ c (z 0)) :
    AnalyticAt ℂ (triangularOverlap f s b c) z := by
  have ev (j : Fin 3) : AnalyticAt ℂ (fun w : Coord 3 => w j) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z
  have H (i : Fin 3) : AnalyticAt ℂ (fun w : Coord 3 => triangularOverlap f s b c w i) z := by
    fin_cases i
    · change AnalyticAt ℂ (fun w : Coord 3 => f (w 0)) z
      exact hf.comp (g := f) (f := fun w : Coord 3 => w 0) (ev 0)
    · change AnalyticAt ℂ (fun w : Coord 3 => s (w 0) * w 1 + b (w 0)) z
      exact ((hs.comp (g := s) (f := fun w : Coord 3 => w 0) (ev 0)).mul (ev 1)).add (hb.comp (g := b) (f := fun w : Coord 3 => w 0) (ev 0))
    · change AnalyticAt ℂ (fun w : Coord 3 => s (w 0) * w 2 + c (w 0)) z
      exact ((hs.comp (g := s) (f := fun w : Coord 3 => w 0) (ev 0)).mul (ev 2)).add (hc.comp (g := c) (f := fun w : Coord 3 => w 0) (ev 0))
  exact AnalyticAt.pi H

theorem triangularOverlap_derivative (f s b c : ℂ → ℂ) (z : Coord 3)
    (hf : DifferentiableAt ℂ f (z 0)) (hs : DifferentiableAt ℂ s (z 0))
    (hb : DifferentiableAt ℂ b (z 0)) (hc : DifferentiableAt ℂ c (z 0)) :
    ∀ w, fderiv ℂ (triangularOverlap f s b c) z w =
      ![deriv f (z 0) * w 0,
        (deriv s (z 0) * z 1 + deriv b (z 0)) * w 0 + s (z 0) * w 1,
        (deriv s (z 0) * z 2 + deriv c (z 0)) * w 0 + s (z 0) * w 2] := by
  intro w
  let ev (j : Fin 3) : Coord 3 →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h0 := hf.hasDerivAt.comp_hasFDerivAt z (ev 0).hasFDerivAt
  have h1 := ((hs.hasDerivAt.comp_hasFDerivAt z (ev 0).hasFDerivAt).mul
      (ev 1).hasFDerivAt).add (hb.hasDerivAt.comp_hasFDerivAt z (ev 0).hasFDerivAt)
  have h2 := ((hs.hasDerivAt.comp_hasFDerivAt z (ev 0).hasFDerivAt).mul
      (ev 2).hasFDerivAt).add (hc.hasDerivAt.comp_hasFDerivAt z (ev 0).hasFDerivAt)
  have ht : DifferentiableAt ℂ (triangularOverlap f s b c) z := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact h0.differentiableAt
    · exact h1.differentiableAt
    · exact h2.differentiableAt
  ext i
  have hi := ((ev i).hasFDerivAt.comp z ht.hasFDerivAt).fderiv
  have q := congrArg (fun L : Coord 3 →L[ℂ] ℂ => L w) hi
  change fderiv ℂ (fun x => ev i (triangularOverlap f s b c x)) z w =
    fderiv ℂ (triangularOverlap f s b c) z w i at q
  rw [← q]
  fin_cases i
  · change (fderiv ℂ (f ∘ ev 0) z) w = deriv f (z 0) * w 0
    rw [h0.fderiv]
    simp [ev]
  · change (fderiv ℂ ((s ∘ ev 0) * (ev 1 : Coord 3 → ℂ) + (b ∘ ev 0)) z) w =
      (deriv s (z 0) * z 1 + deriv b (z 0)) * w 0 + s (z 0) * w 1
    rw [h1.fderiv]
    simp [ev]
    ring
  · change (fderiv ℂ ((s ∘ ev 0) * (ev 2 : Coord 3 → ℂ) + (c ∘ ev 0)) z) w =
      (deriv s (z 0) * z 2 + deriv c (z 0)) * w 0 + s (z 0) * w 2
    rw [h2.fderiv]
    simp [ev]
    ring

abbrev Real4 := (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def realCoordinates : Plane ≃L[ℝ] Real4 :=
  Complex.equivRealProdCLM.prodCongr Complex.equivRealProdCLM

noncomputable def quotientMap : Plane →+ Torus4 where
  toFun p := ((p.1.re, p.1.im), (p.2.re, p.2.im))
  map_zero' := by simp
  map_add' p q := by simp [Complex.add_re, Complex.add_im]

noncomputable def torusWindow (p : Plane) : OpenPartialHomeomorph Plane Torus4 :=
  realCoordinates.toHomeomorph.toOpenPartialHomeomorph.trans
    (((circleWindow p.1.re).prod (circleWindow p.1.im)).prod
      ((circleWindow p.2.re).prod (circleWindow p.2.im)))

theorem torusWindow_source (p : Plane) : p ∈ (torusWindow p).source := by
  exact ⟨mem_univ _, ⟨⟨circleWindow_source _, circleWindow_source _⟩,
    ⟨circleWindow_source _, circleWindow_source _⟩⟩⟩

theorem torusWindow_cover (q : Torus4) :
    ∃ p : Plane, q ∈ (torusWindow p).target := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective d
  let p : Plane := (⟨a, b⟩, ⟨c, d⟩)
  exact ⟨p, (torusWindow p).map_source (torusWindow_source p)⟩

theorem torusWindows_translate (p p' : Plane) (q : Torus4)
    (hq : q ∈ (torusWindow p).target) (hq' : q ∈ (torusWindow p').target) :
    ∃ δ : Plane, (torusWindow p').symm =ᶠ[𝓝 q]
      (fun r => (torusWindow p).symm r + δ) := by
  let e := torusWindow p
  let e' := torusWindow p'
  let δ : Plane := e'.symm q - e.symm q
  have hd : quotientMap δ = 0 := by
    rw [map_sub]
    change e' (e'.symm q) - e (e.symm q) = 0
    rw [e'.right_inv hq', e.right_inv hq, sub_self]
  refine ⟨δ, ?_⟩
  have hp : e.symm q + δ ∈ e'.source := by
    have H : e.symm q + δ = e'.symm q := by dsimp [δ]; abel
    rw [H]
    exact e'.map_target hq'
  have hc : ContinuousAt (fun r => e.symm r + δ) q :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq)).add continuousAt_const
  have hn := hc (e'.open_source.mem_nhds hp)
  filter_upwards [e.open_target.mem_nhds hq, hn] with r hr hs
  have hex : e' (e.symm r + δ) = r := by
    change quotientMap (e.symm r + δ) = r
    rw [map_add, hd, add_zero]
    exact e.right_inv hr
  change e'.symm r = e.symm r + δ
  exact (congrArg (fun q => e'.symm q) hex.symm).trans (e'.left_inv hs)

theorem twist_add (z : ℂ) (p q : Plane) :
    twist z (p + q) = twist z p + twist z q := by
  apply Prod.ext <;> simp [twist, mul_add] <;> ring

theorem twistInfinity_add (z : ℂ) (p q : Plane) :
    twistInfinity z (p + q) = twistInfinity z p + twistInfinity z q := by
  apply Prod.ext <;> simp [twistInfinity, mul_add] <;> ring

abbrev ChartModel := ℂ × Plane

noncomputable def modelCoordinates : ChartModel ≃L[ℂ] Coord 3 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => ![p.1, p.2.1, p.2.2]
    invFun := fun z => (z 0, z 1, z 2)
    left_inv := by intro ⟨a, b, c⟩; rfl
    right_inv := by intro w; ext i; fin_cases i <;> rfl
    map_add' := by intro p q; ext i; fin_cases i <;> rfl
    map_smul' := by intro r p; ext i; fin_cases i <;> rfl }

abbrev InfinityDisk := {q : NearInfinity // ‖q.1.1‖ ≤ 1}
abbrev InfinityOpen := {q : NearInfinity // ‖q.1.1‖ < 1}

noncomputable def infinityOpenMap (q : InfinityOpen) : Base := infinityIncl q.1

theorem infinityOpenEmbedding : IsOpenEmbedding infinityOpenMap := by
  letI : CompactSpace InfinityDisk := isCompact_iff_compactSpace.mp
    (compactGraphDisk (fun w : ℂ => w - w ^ 8) (continuous_id.sub (continuous_id.pow 8)) 1)
  let F : InfinityDisk → Base := fun q => infinityIncl q.1
  have hF : IsClosedEmbedding F := (infinityIncl_cont.comp continuous_subtype_val).isClosedEmbedding
    (infinityIncl_inj.comp Subtype.val_injective)
  let lift : InfinityOpen → InfinityDisk := fun q => ⟨q.1, q.2.le⟩
  have hlift : IsEmbedding lift := by
    refine ⟨?_, fun _ _ h => Subtype.ext
      (congrArg (fun z : InfinityDisk => z.1) h)⟩
    constructor
    change TopologicalSpace.induced (fun z : InfinityOpen => z.1) inferInstance =
      TopologicalSpace.induced lift (TopologicalSpace.induced (fun z : InfinityDisk => z.1) inferInstance)
    rw [induced_compose]
    rfl
  have he : IsEmbedding infinityOpenMap := hF.isEmbedding.comp hlift
  refine ⟨he, ?_⟩
  have h_infty : (OnePoint.infty : Base) ∈ range infinityOpenMap :=
    ⟨⟨infinityPoint, by norm_num [infinityPoint]⟩, by simp [infinityOpenMap, infinityIncl, infinityPoint]⟩
  have hpre : OnePoint.some ⁻¹' range infinityOpenMap = {p : Affine | 1 < ‖p.1.1‖} := by
    ext p
    constructor
    · rintro ⟨q, hq⟩
      by_cases hw : q.1.1.1 = 0
      · simp [infinityOpenMap, infinityIncl, hw] at hq
      · simp only [infinityOpenMap, infinityIncl, dif_neg hw] at hq
        have h := OnePoint.coe_injective hq
        have hn := q.2
        change ‖q.1.1.1‖ < 1 at hn
        rw [← h]
        change 1 < ‖q.1.1.1⁻¹‖
        rw [norm_inv]
        simpa using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1) (norm_pos_iff.mpr hw)).mpr hn
    · intro hp
      change 1 < ‖p.1.1‖ at hp
      have hz : p.1.1 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hp
        norm_num at hp
      refine ⟨⟨invertAffine p hz, ?_⟩, ?_⟩
      · change ‖p.1.1⁻¹‖ < 1
        rw [norm_inv]
        simpa using (inv_lt_inv₀ (norm_pos_iff.mpr hz) (by norm_num : (0 : ℝ) < 1)).mpr hp
      · have hn : (invertAffine p hz).1.1 ≠ 0 := inv_ne_zero hz
        simp only [infinityOpenMap, infinityIncl, dif_neg hn]
        rw [invertAffine_inv]
  rw [OnePoint.isOpen_iff_of_mem h_infty, hpre]
  have hclosed : ({p : Affine | 1 < ‖p.1.1‖} : Set Affine)ᶜ = {p : Affine | ‖p.1.1‖ ≤ 1} := by
    ext p
    change (¬ 1 < ‖p.1.1‖) ↔ _
    exact not_lt
  rw [hclosed]
  exact ⟨isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const,
    compactGraphDisk (fun z : ℂ => z ^ 7 - 1) ((continuous_id.pow 7).sub continuous_const) 1⟩

theorem triangularOverlap_det (f s b c : ℂ → ℂ) (z : Coord 3)
    (hf : DifferentiableAt ℂ f (z 0)) (hs : DifferentiableAt ℂ s (z 0))
    (hb : DifferentiableAt ℂ b (z 0)) (hc : DifferentiableAt ℂ c (z 0)) :
    LinearMap.det (fderiv ℂ (triangularOverlap f s b c) z).toLinearMap =
      deriv f (z 0) * s (z 0) ^ 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin 3)), Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, triangularOverlap_derivative f s b c z hf hs hb hc]
  simp [pow_two, mul_assoc]

structure TorusChartData (M : Type) [TopologicalSpace M] where
  chart : M → OpenPartialHomeomorph M (Coord 3)
  covers : ∀ p, p ∈ (chart p).source
  coefficient : M → Coord 3 → ℂ
  speed : M → Coord 3 → ℂ
  analytic_coefficient : ∀ p, AnalyticOnNhd ℂ (coefficient p) (chart p).target
  analytic_speed : ∀ p, AnalyticOnNhd ℂ (speed p) (chart p).target
  coefficient_ne : ∀ p z, z ∈ (chart p).target → coefficient p z ≠ 0
  speed_ne : ∃ p, speed p (chart p p) ≠ 0
  speed_zero : ∃ p, speed p (chart p p) = 0
  overlap : ∀ x y p, p ∈ (chart x).source → p ∈ (chart y).source →
    ∃ f s b c : ℂ → ℂ,
      let u := chart x p
      let v := chart y p
      AnalyticAt ℂ f (u 0) ∧ AnalyticAt ℂ s (u 0) ∧
        AnalyticAt ℂ b (u 0) ∧ AnalyticAt ℂ c (u 0) ∧
        ((chart y ∘ (chart x).symm) =ᶠ[𝓝 u] triangularOverlap f s b c) ∧
        coefficient x u = coefficient y v * (deriv f (u 0) * s (u 0) ^ 2) ∧
        speed y v = s (u 0) * speed x u

theorem solveFromTorusCharts {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M] (A : TorusChartData M) :
    @OMA.S_mo_230655.claim := by
  letI Cs : ChartedSpace (Coord 3) M := chartsFrom A.chart A.covers
  letI Am : IsManifold 𝓘(ℂ, Coord 3) ω M := regularCharts A.chart A.covers (by
    intro x y z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    let p := (A.chart x).symm z
    have hx : p ∈ (A.chart x).source := (A.chart x).map_target hz.1
    have hy : p ∈ (A.chart y).source := hz.2
    have hxp : A.chart x p = z := (A.chart x).right_inv hz.1
    obtain ⟨f, s, b, c, hf, hs, hb, hc, he, _, _⟩ := A.overlap x y p hx hy
    rw [hxp] at hf hs hb hc he
    exact (triangularOverlap_analytic f s b c z hf hs hb hc).congr he.symm)
  have Avol : OMA.S_mo_230655.HasHolomorphicVolumeForm 3 M := by
    refine ⟨A.coefficient, A.analytic_coefficient, ?_, ?_⟩
    · intro x p hp
      exact A.coefficient_ne x _ ((A.chart x).map_source hp)
    · intro x y p hp
      change A.coefficient x (A.chart x p) = A.coefficient y (A.chart y p) *
        LinearMap.det (fderiv ℂ (A.chart y ∘ (A.chart x).symm) (A.chart x p)).toLinearMap
      obtain ⟨f, s, b, c, hf, hs, hb, hc, he, hd, _⟩ := A.overlap x y p hp.1 hp.2
      rw [he.fderiv_eq, triangularOverlap_det f s b c _ hf.differentiableAt
        hs.differentiableAt hb.differentiableAt hc.differentiableAt]
      exact hd
  let w : M → Coord 3 → Coord 3 := fun x z => vertical (A.speed x z)
  have hw : ∀ p, AnalyticOnNhd ℂ (w p) (A.chart p).target := by
    intro p z hz
    have h (i : Fin 3) : AnalyticAt ℂ (fun a => w p a i) z := by
      fin_cases i
      · exact analyticAt_const
      · exact A.analytic_speed p z hz
      · exact analyticAt_const
    exact AnalyticAt.pi h
  apply assemble Avol w hw
  · intro x y p hx hy
    change fderiv ℂ (A.chart y ∘ (A.chart x).symm) (A.chart x p) (w x (A.chart x p)) =
      w y (A.chart y p)
    obtain ⟨f, s, b, c, hf, hs, hb, hc, he, _, hv⟩ := A.overlap x y p hx hy
    rw [he.fderiv_eq, triangularOverlap_derivative f s b c _ hf.differentiableAt
      hs.differentiableAt hb.differentiableAt hc.differentiableAt]
    ext i
    fin_cases i <;> simp [w, vertical, hv]
  · obtain ⟨p, hp⟩ := A.speed_ne
    refine ⟨p, ?_⟩
    intro h
    exact hp (congrFun h 1)
  · obtain ⟨p, hp⟩ := A.speed_zero
    refine ⟨p, ?_⟩
    change vertical (A.speed p (A.chart p p)) = 0
    rw [hp]
    ext i
    fin_cases i <;> rfl

def graphSwap (f g : ℂ → ℂ) : GraphCurve f g ≃ₜ GraphCurve g f where
  toFun p := ⟨(p.1.2, p.1.1), p.property.symm⟩
  invFun p := ⟨(p.1.2, p.1.1), p.property.symm⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val) |>.subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val) |>.subtype_mk _

theorem normalizedGraphLocal (f : ℂ → ℂ) (p : GraphCurve f (fun y => y ^ 2))
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hbranch : p.1.2 = 0 → deriv f p.1.1 ≠ 0) :
    ∃ (c : OpenPartialHomeomorph (GraphCurve f (fun y => y ^ 2)) ℂ) (usesY : Bool),
      p ∈ c.source ∧
        (∀ q, c q = if usesY then q.1.2 else q.1.1) ∧
        AnalyticOnNhd ℂ (fun z => (c.symm z).1) c.target ∧
        (∀ q ∈ c.source, if usesY then deriv f q.1.1 ≠ 0 else q.1.2 ≠ 0) ∧
        (usesY = true ↔ p.1.2 = 0) := by
  let g : ℂ → ℂ := fun z => z ^ 2
  have hg (z : ℂ) : AnalyticAt ℂ g z := analyticAt_id.pow 2
  by_cases hp : p.1.2 = 0
  · let e := graphSwap f g
    obtain ⟨c, hc, hco, hca, hreg⟩ := graphLocal (e p) hg hf (hbranch hp)
    let d := e.toOpenPartialHomeomorph.trans c
    refine ⟨d, true, ⟨mem_univ _, hc⟩, fun q => hco (e q), ?_, ?_, by simp [hp]⟩
    · intro z hz
      have h := hca z hz.1
      change AnalyticAt ℂ (fun z => ((c.symm z).1.2, (c.symm z).1.1)) z
      have h₁ := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h
      have h₂ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h
      exact h₁.prod h₂
    · intro q hq
      exact hreg (e q) hq.2
  · have H (z : ℂ) : deriv g z = 2 * z := by
      simp [g, (hasDerivAt_pow 2 z).deriv]
    obtain ⟨c, hc, hco, hca, hreg⟩ := graphLocal (f := f) (g := g) p hf hg
      (by rw [H]; exact mul_ne_zero (by norm_num) hp)
    refine ⟨c, false, hc, hco, hca, ?_, by simp [hp]⟩
    intro q hq hzero
    have hh := hreg q hq
    rw [H, hzero, mul_zero] at hh
    exact hh rfl

theorem affineBranchCondition (p : Affine) (hp : p.1.2 = 0) :
    deriv (fun z : ℂ => z ^ 7 - 1) p.1.1 ≠ 0 := by
  have hx : p.1.1 ≠ 0 := by
    intro hx
    have H := p.property
    rw [hx, hp] at H
    norm_num at H
  have H : deriv (fun z : ℂ => z ^ 7 - 1) p.1.1 = 7 * p.1.1 ^ 6 := by
    simpa using ((hasDerivAt_pow 7 p.1.1).sub_const 1).deriv
  rw [H]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)

theorem infinityBranchCondition :
    deriv (fun z : ℂ => z - z ^ 8) infinityPoint.1.1 ≠ 0 := by
  change deriv (fun z : ℂ => z - z ^ 8) 0 ≠ 0
  have H := ((hasDerivAt_id (0 : ℂ)).sub (hasDerivAt_pow 8 0)).deriv
  change deriv (fun z : ℂ => z - z ^ 8) 0 = _ at H
  rw [H]
  norm_num

noncomputable def infinityJ (p : Plane) : Plane := (star p.2, -star p.1)

theorem twistInfinity_as_twist (z : ℂ) (p : Plane) :
    twistInfinity z p = twist (-z) (infinityJ p) := by
  apply Prod.ext <;> simp [twistInfinity, twist, infinityJ] <;> ring

noncomputable def untwistInfinity (z : ℂ) (p : Plane) : Plane :=
  let q := untwist (-z) p
  (-star q.2, star q.1)

theorem untwistInfinity_twistInfinity (z : ℂ) (p : Plane) :
    untwistInfinity z (twistInfinity z p) = p := by
  rw [twistInfinity_as_twist]
  simp [untwistInfinity, untwist_twist, infinityJ]

theorem twistInfinity_untwistInfinity (z : ℂ) (p : Plane) :
    twistInfinity z (untwistInfinity z p) = p := by
  rw [twistInfinity_as_twist]
  have h : infinityJ (untwistInfinity z p) = untwist (-z) p := by
    simp [infinityJ, untwistInfinity]
  rw [h, twist_untwist]

theorem affineProjection_proper : IsProperMap (fun p : Affine => p.1.1) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  have hc : Continuous (fun p : Affine => p.1.1) := continuous_fst.comp continuous_subtype_val
  refine ⟨hc, ?_⟩
  intro S hs
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact (compactGraphDisk (fun z : ℂ => z ^ 7 - 1) ((continuous_id.pow 7).sub continuous_const) R)
    |>.of_isClosed_subset (hs.isClosed.preimage hc) (fun p hp => hR p.1.1 hp)

theorem sqRoot_exists (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
  ⟨z ^ ((2 : ℂ)⁻¹), by simpa using Complex.cpow_nat_inv_pow z (n := 2) (by decide)⟩

theorem affineProjection_open : IsOpenMap (fun p : Affine => p.1.1) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨p, hp, rfl⟩
  by_cases hy : p.1.2 = 0
  · obtain ⟨V, hV, hUeq⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU
    have hpV : p.1 ∈ V := by
      change p ∈ Subtype.val ⁻¹' V
      rwa [hUeq]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
    let f : ℂ → ℂ := fun z => z ^ 7 - 1
    have hfc : Continuous f := (continuous_id.pow 7).sub continuous_const
    have hf0 : f p.1.1 = 0 := by
      change p.1.1 ^ 7 - 1 = 0
      rw [← p.property, hy]
      norm_num
    have hnh : Metric.ball (0 : ℂ) (ε ^ 2) ∈ 𝓝 (f p.1.1) := by
      rw [hf0]
      exact Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [Metric.ball_mem_nhds p.1.1 hε, hfc.continuousAt.preimage_mem_nhds hnh]
      with x hx hfx
    obtain ⟨y, hysq⟩ := sqRoot_exists (f x)
    refine ⟨⟨(x, y), hysq⟩, ?_, rfl⟩
    rw [← hUeq]
    apply hball
    have hb : ‖f x‖ < ε ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hfx
    have hy' : ‖y‖ < ε := by
      rw [← hysq, norm_pow] at hb
      nlinarith [norm_nonneg y]
    change dist (x, y) p.1 < ε
    rw [Prod.dist_eq, max_lt_iff, hy, dist_zero_right]
    exact ⟨hx, hy'⟩
  · let f : ℂ → ℂ := fun z => z ^ 7 - 1
    let g : ℂ → ℂ := fun z => z ^ 2
    have hf (z : ℂ) : AnalyticAt ℂ f z := (analyticAt_id.pow 7).sub analyticAt_const
    have hg (z : ℂ) : AnalyticAt ℂ g z := analyticAt_id.pow 2
    have H₁ : deriv g p.1.2 = 2 * p.1.2 := by
      simpa [g] using (hasDerivAt_pow 2 p.1.2).deriv
    obtain ⟨c, hc, hco, _, _⟩ := graphLocal (f := f) (g := g) p hf hg
      (H₁ ▸ mul_ne_zero (by norm_num) hy)
    have ht : p.1.1 ∈ c.target := hco p ▸ c.map_source hc
    have hi : c.symm p.1.1 = p := by
      rw [← hco p, c.left_inv hc]
    have hcc : ContinuousAt (c.symm : ℂ → Affine) p.1.1 :=
      c.continuousOn_symm.continuousAt (c.open_target.mem_nhds ht)
    have hn : U ∈ 𝓝 (c.symm p.1.1) := by
      rw [hi]
      exact hU.mem_nhds hp
    filter_upwards [c.open_target.mem_nhds ht, hcc.preimage_mem_nhds hn] with x hx hx'
    exact ⟨c.symm x, hx', (hco (c.symm x)).symm.trans (c.right_inv hx)⟩

theorem affineProjection_surj : Function.Surjective (fun p : Affine => p.1.1) := by
  intro x
  obtain ⟨y, hy⟩ := sqRoot_exists (x ^ 7 - 1)
  exact ⟨⟨(x, y), hy⟩, rfl⟩

instance affinePreconnected : PreconnectedSpace Affine := by
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  rcases U.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  right
  rcases Uᶜ.eq_empty_or_nonempty with h' | h'
  · simpa using congrArg compl h'
  let f : Affine → ℂ := fun p => p.1.1
  have clopenFull (V : Set Affine) (hV : IsClopen V) (hne : V.Nonempty) : f '' V = univ := by
    have hv : IsClopen (f '' V) := ⟨affineProjection_proper.isClosedMap V hV.1,
      affineProjection_open V hV.2⟩
    rcases isClopen_iff.mp hv with he | hfull
    · exact False.elim ((hne.image f).ne_empty he)
    · exact hfull
  obtain ⟨p, hp, hpf⟩ : (1 : ℂ) ∈ f '' U := clopenFull U hU h ▸ mem_univ _
  obtain ⟨q, hq, hqf⟩ : (1 : ℂ) ∈ f '' Uᶜ := clopenFull Uᶜ hU.compl h' ▸ mem_univ _
  have uniqueAtOne (r : Affine) (hr : f r = 1) : r.1.2 = 0 := by
    change r.1.1 = 1 at hr
    have hh := r.property
    rw [hr] at hh
    simpa [pow_two] using hh
  have hpq : p = q := Subtype.ext (Prod.ext (hpf.trans hqf.symm)
    ((uniqueAtOne p hpf).trans (uniqueAtOne q hqf).symm))
  exact False.elim (hq (hpq ▸ hp))

instance affineNoncompact : NoncompactSpace Affine := by
  constructor
  intro hc
  have hu : IsCompact (univ : Set ℂ) := by
    rw [← affineProjection_surj.range_eq, ← image_univ]
    exact hc.image (continuous_fst.comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := hu.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have H := hC ((|C| + 1 : ℝ) : ℂ) (mem_univ _)
  have hp : (0 : ℝ) ≤ |C| + 1 := by positivity
  change ‖((↑(|C| + 1) : ℂ))‖ ≤ C at H
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at H
  linarith [le_abs_self C]

instance baseSecondCountable : SecondCountableTopology Base := by
  let large (n : ℕ) : Set Base := {q | match q with
    | none => True
    | some p => (n : ℝ) < ‖p.1.1‖}
  let B₀ := TopologicalSpace.countableBasis Affine
  let B₁ : Set (Set Base) := (fun T => OnePoint.some '' T) '' B₀
  let B := B₁ ∪ range large
  let b₀ := TopologicalSpace.isBasis_countableBasis Affine
  have largeOpen (n : ℕ) : IsOpen (large n) := by
    have h₀ : (OnePoint.infty : Base) ∈ large n := trivial
    apply (OnePoint.isOpen_iff_of_mem h₀).mpr
    have h : (OnePoint.some ⁻¹' large n)ᶜ = {p : Affine | ‖p.1.1‖ ≤ n} := by
      ext p
      change (¬ (n : ℝ) < ‖p.1.1‖) ↔ _
      exact not_lt
    rw [h]
    exact ⟨isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const,
      compactGraphDisk (fun z : ℂ => z ^ 7 - 1) ((continuous_id.pow 7).sub continuous_const) n⟩
  have basisOpen (T : Set Base) (hT : T ∈ B) : IsOpen T := by
    rcases hT with ⟨U, hU, rfl⟩ | ⟨n, rfl⟩
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (b₀.isOpen hU)
    · exact largeOpen n
  have smaller (U : Set Base) (hU : IsOpen U) (x : Base) (hx : x ∈ U) :
      ∃ V ∈ B, x ∈ V ∧ V ⊆ U := by
    cases x with
    | some p =>
      let S : Set Affine := OnePoint.some ⁻¹' U
      obtain ⟨T, hT, hp, hTU⟩ := b₀.exists_subset_of_mem_open (show p ∈ S from hx)
        (hU.preimage OnePoint.continuous_coe)
      exact ⟨OnePoint.some '' T, Or.inl ⟨T, hT, rfl⟩, ⟨p, hp, rfl⟩,
        fun _ h => by obtain ⟨q, hq, rfl⟩ := h; exact hTU hq⟩
    | none =>
      obtain ⟨_, hc⟩ := (OnePoint.isOpen_iff_of_mem hx).mp hU
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
        (continuous_fst.comp continuous_subtype_val).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_gt C
      refine ⟨large n, Or.inr ⟨n, rfl⟩, trivial, ?_⟩
      intro q hq
      cases q with
      | none => exact hx
      | some p =>
        by_contra hp
        have hle := hC p hp
        change (n : ℝ) < ‖p.1.1‖ at hq
        change ‖p.1.1‖ ≤ C at hle
        linarith
  refine ⟨⟨B, ((TopologicalSpace.countable_countableBasis Affine).image _).union
    (countable_range large), ?_⟩⟩
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    let V : Set (Set Base) := {T | T ∈ B ∧ T ⊆ U}
    have h : U = ⋃₀ V := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨T, hT, hTx, hTU⟩ := smaller U hU x hx
        exact ⟨T, ⟨hT, hTU⟩, hTx⟩
      · rintro x ⟨T, hT, hx⟩
        exact hT.2 hx
    rw [h]
    exact @isOpen_sUnion _ (TopologicalSpace.generateFrom B) V
      (fun T hT => TopologicalSpace.isOpen_generateFrom_of_mem hT.1)
  · intro hU
    change TopologicalSpace.GenerateOpen B U at hU
    induction hU with
    | basic T hT => exact basisOpen T hT
    | univ => exact isOpen_univ
    | inter _ _ _ _ h₁ h₂ => exact h₁.inter h₂
    | sUnion V _ hV => exact isOpen_sUnion hV

theorem twist_continuous : Continuous (fun p : ChartModel => twist p.1 p.2) := by
  have P₁ : Continuous (fun p : ChartModel => p.2.1) := continuous_fst.comp continuous_snd
  have P₂ : Continuous (fun p : ChartModel => p.2.2) := continuous_snd.comp continuous_snd
  exact (P₁.add (continuous_fst.mul (Complex.continuous_conj.comp P₂))).prodMk
    (P₂.sub (continuous_fst.mul (Complex.continuous_conj.comp P₁)))

theorem untwist_continuous : Continuous (fun p : ChartModel => untwist p.1 p.2) := by
  have P₁ : Continuous (fun p : ChartModel => p.2.1) := continuous_fst.comp continuous_snd
  have P₂ : Continuous (fun p : ChartModel => p.2.2) := continuous_snd.comp continuous_snd
  have hd : Continuous (fun p : ChartModel => twistDen p.1) :=
    continuous_const.add (continuous_fst.mul (Complex.continuous_conj.comp continuous_fst))
  exact ((P₁.sub (continuous_fst.mul (Complex.continuous_conj.comp P₂))).div hd
      (fun p => twistDen_ne p.1)).prodMk
    ((P₂.add (continuous_fst.mul (Complex.continuous_conj.comp P₁))).div hd
      (fun p => twistDen_ne p.1))

theorem twistInfinity_continuous :
    Continuous (fun p : ChartModel => twistInfinity p.1 p.2) := by
  have P₁ : Continuous (fun p : ChartModel => p.2.1) := continuous_fst.comp continuous_snd
  have P₂ : Continuous (fun p : ChartModel => p.2.2) := continuous_snd.comp continuous_snd
  exact ((continuous_fst.mul P₁).add (Complex.continuous_conj.comp P₂)).prodMk
    ((continuous_fst.mul P₂).sub (Complex.continuous_conj.comp P₁))

theorem untwistInfinity_continuous :
    Continuous (fun p : ChartModel => untwistInfinity p.1 p.2) := by
  have h : Continuous (fun p : ChartModel => untwist (-p.1) p.2) :=
    untwist_continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  exact (Complex.continuous_conj.comp (continuous_snd.comp h)).neg.prodMk
    (Complex.continuous_conj.comp (continuous_fst.comp h))

def fiberTwistingChart (U : Set ℂ) (hU : IsOpen U) (t : ℂ → ℂ) (ht : ContinuousOn t U)
    (F G : ℂ → Plane → Plane) (hF : Continuous (fun p : ChartModel => F p.1 p.2))
    (hG : Continuous (fun p : ChartModel => G p.1 p.2))
    (hFG : ∀ a, Function.LeftInverse (F a) (G a))
    (hGF : ∀ a, Function.LeftInverse (G a) (F a)) :
    OpenPartialHomeomorph ChartModel ChartModel := by
  let S : Set ChartModel := Prod.fst ⁻¹' U
  have hparam : ContinuousOn (fun p : ChartModel => (t p.1, p.2)) S :=
    (ht.comp continuous_fst.continuousOn (fun _ hp => hp)).prodMk continuous_snd.continuousOn
  exact {
    toPartialEquiv := {
      toFun := fun p => (p.1, F (t p.1) p.2)
      invFun := fun p => (p.1, G (t p.1) p.2)
      source := S
      target := S
      map_source' := fun _ h => h
      map_target' := fun _ h => h
      left_inv' := fun p _ => Prod.ext rfl (hGF (t p.1) p.2)
      right_inv' := fun p _ => Prod.ext rfl (hFG (t p.1) p.2) }
    open_source := hU.preimage continuous_fst
    open_target := hU.preimage continuous_fst
    continuousOn_toFun := continuous_fst.continuousOn.prodMk (hF.comp_continuousOn hparam)
    continuousOn_invFun := continuous_fst.continuousOn.prodMk (hG.comp_continuousOn hparam) }

noncomputable def torusChart (a : OpenPartialHomeomorph Base ℂ) (p : Plane)
    (t : ℂ → ℂ) (ht : ContinuousOn t a.target) (atInfinity : Bool) :
    OpenPartialHomeomorph Candidate (Coord 3) :=
  let f := if atInfinity then
    fiberTwistingChart a.target a.open_target t ht twistInfinity untwistInfinity
      twistInfinity_continuous untwistInfinity_continuous twistInfinity_untwistInfinity
      untwistInfinity_twistInfinity
    else
    fiberTwistingChart a.target a.open_target t ht twist untwist
      twist_continuous untwist_continuous twist_untwist untwist_twist
  ((a.prod (torusWindow p).symm).trans f).trans modelCoordinates.toHomeomorph.toOpenPartialHomeomorph

theorem torusChart_source (a : OpenPartialHomeomorph Base ℂ) (p : Plane)
    (t : ℂ → ℂ) (ht : ContinuousOn t a.target) (atInfinity : Bool)
    (q : Candidate) (hq : q.1 ∈ a.source) (hv : q.2 ∈ (torusWindow p).target) :
    q ∈ (torusChart a p t ht atInfinity).source := by
  cases atInfinity <;>
    exact ⟨⟨⟨hq, hv⟩, a.map_source hq⟩, mem_univ _⟩

noncomputable def fiberCoordinates (atInfinity : Bool) (t : ℂ) (v : Plane) : Plane :=
  if atInfinity then twistInfinity t v else twist t v

theorem fiberCoordinates_add (atInfinity : Bool) (t : ℂ) (v w : Plane) :
    fiberCoordinates atInfinity t (v + w) =
      fiberCoordinates atInfinity t v + fiberCoordinates atInfinity t w := by
  cases atInfinity
  · exact twist_add t v w
  · exact twistInfinity_add t v w

theorem fiberCoordinates_analytic (atInfinity : Bool) (v : Plane) (t : ℂ) :
    AnalyticAt ℂ (fun a => fiberCoordinates atInfinity a v) t := by
  cases atInfinity
  · exact analytic_twist_translate v t (mem_univ t)
  · exact analytic_twistInfinity_translate v t (mem_univ t)

theorem torusChart_apply (a : OpenPartialHomeomorph Base ℂ) (p : Plane)
    (t : ℂ → ℂ) (ht : ContinuousOn t a.target) (atInfinity : Bool) (q : Candidate) :
    torusChart a p t ht atInfinity q =
      modelCoordinates (a q.1, fiberCoordinates atInfinity (t (a q.1)) ((torusWindow p).symm q.2)) := by
  cases atInfinity <;> rfl

theorem torusChart_source_iff (a : OpenPartialHomeomorph Base ℂ) (p : Plane)
    (t : ℂ → ℂ) (ht : ContinuousOn t a.target) (atInfinity : Bool) (q : Candidate) :
    q ∈ (torusChart a p t ht atInfinity).source ↔
      q.1 ∈ a.source ∧ q.2 ∈ (torusWindow p).target := by
  constructor
  · cases atInfinity <;> exact fun h => h.1.1
  · exact fun h => torusChart_source a p t ht atInfinity q h.1 h.2

structure BasePencil where
  chart : Base → OpenPartialHomeomorph Base ℂ
  covers : ∀ p, p ∈ (chart p).source
  atInfinity : Base → Bool
  parameter : Base → ℂ → ℂ
  coefficient : Base → ℂ → ℂ
  speed : Base → ℂ → ℂ
  parm_analytic : ∀ p, AnalyticOnNhd ℂ (parameter p) (chart p).target
  coeff_analytic : ∀ p, AnalyticOnNhd ℂ (coefficient p) (chart p).target
  speed_analytic : ∀ p, AnalyticOnNhd ℂ (speed p) (chart p).target
  coeff_ne : ∀ p z, z ∈ (chart p).target → coefficient p z ≠ 0
  speed_ne : ∃ p, speed p (chart p p) ≠ 0
  speed_zero : ∃ p, speed p (chart p p) = 0
  overlap : ∀ x y p, p ∈ (chart x).source → p ∈ (chart y).source →
    ∃ f s : ℂ → ℂ,
      let u := chart x p
      let v := chart y p
      AnalyticAt ℂ f u ∧ AnalyticAt ℂ s u ∧
        ((chart y ∘ (chart x).symm) =ᶠ[𝓝 u] f) ∧
        (∀ᶠ z in 𝓝 u, ∀ h : Plane,
          fiberCoordinates (atInfinity y) (parameter y (f z)) h =
            s z • fiberCoordinates (atInfinity x) (parameter x z) h) ∧
        coefficient x u = coefficient y v * (deriv f u * s u ^ 2) ∧
        speed y v = s u * speed x u

noncomputable def liftCenter (q : Torus4) : Plane := (torusWindow_cover q).choose

theorem liftCenter_mem (q : Torus4) : q ∈ (torusWindow (liftCenter q)).target :=
  (torusWindow_cover q).choose_spec

noncomputable def liftedChart (D : BasePencil) (p : Candidate) :
    OpenPartialHomeomorph Candidate (Coord 3) :=
  torusChart (D.chart p.1) (liftCenter p.2) (D.parameter p.1)
    ((D.parm_analytic p.1).continuousOn) (D.atInfinity p.1)

theorem liftedChart_covers (D : BasePencil) (p : Candidate) : p ∈ (liftedChart D p).source :=
  torusChart_source _ _ _ _ _ _ (D.covers p.1) (liftCenter_mem p.2)

theorem liftedChart_base (D : BasePencil) (x p : Candidate) :
    liftedChart D x p 0 = D.chart x.1 p.1 := by
  unfold liftedChart
  rw [torusChart_apply]
  rfl

theorem liftedChart_image (D : BasePencil) (x : Candidate) {z : Coord 3}
    (hz : z ∈ (liftedChart D x).target) : z 0 ∈ (D.chart x.1).target := by
  let p := (liftedChart D x).symm z
  have hp := (liftedChart D x).map_target hz
  have h := (torusChart_source_iff _ _ _ _ _ p).mp hp
  rw [← (liftedChart D x).right_inv hz, liftedChart_base]
  exact (D.chart x.1).map_source h.1

theorem liftedChart_overlap (D : BasePencil) (x y p : Candidate)
    (hx : p ∈ (liftedChart D x).source) (hy : p ∈ (liftedChart D y).source) :
    ∃ f s b c : ℂ → ℂ,
      let u := liftedChart D x p
      let v := liftedChart D y p
      AnalyticAt ℂ f (u 0) ∧ AnalyticAt ℂ s (u 0) ∧
        AnalyticAt ℂ b (u 0) ∧ AnalyticAt ℂ c (u 0) ∧
        ((liftedChart D y ∘ (liftedChart D x).symm) =ᶠ[𝓝 u] triangularOverlap f s b c) ∧
        D.coefficient x.1 (u 0) = D.coefficient y.1 (v 0) * (deriv f (u 0) * s (u 0) ^ 2) ∧
        D.speed y.1 (v 0) = s (u 0) * D.speed x.1 (u 0) := by
  let A := D.chart x.1
  let B := D.chart y.1
  let Q := liftedChart D x
  let R := liftedChart D y
  let u := Q p
  let u₀ := A p.1
  have U₀ : u 0 = u₀ := liftedChart_base D x p
  have xmem := (torusChart_source_iff _ _ _ _ _ p).mp hx
  have ymem := (torusChart_source_iff _ _ _ _ _ p).mp hy
  obtain ⟨f, s, hf, hs, hF, hscale, hco, hspeed⟩ :=
    D.overlap x.1 y.1 p.1 xmem.1 ymem.1
  obtain ⟨δ, hδ⟩ := torusWindows_translate (liftCenter x.2) (liftCenter y.2)
    p.2 xmem.2 ymem.2
  let transAdd (a : ℂ) := fiberCoordinates (D.atInfinity y.1) (D.parameter y.1 (f a)) δ
  have hfu : f u₀ = B p.1 := by
    have hu := hF.eq_of_nhds
    change B (A.symm u₀) = f u₀ at hu
    rw [A.left_inv xmem.1] at hu
    exact hu.symm
  have hT : AnalyticAt ℂ transAdd u₀ :=
    (fiberCoordinates_analytic (D.atInfinity y.1) δ _).comp
      (((D.parm_analytic y.1) (f u₀) (hfu ▸ B.map_source ymem.1)).comp hf)
  refine ⟨f, s, fun z => (transAdd z).1, fun z => (transAdd z).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [liftedChart_base] using hf
  · simpa only [liftedChart_base] using hs
  · rw [liftedChart_base]
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (transAdd u₀) |>.comp hT
  · rw [liftedChart_base]
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (transAdd u₀) |>.comp hT
  · have Hq : u ∈ Q.target := Q.map_source hx
    have hc : ContinuousAt (Q.symm : Coord 3 → Candidate) u :=
      Q.continuousOn_symm.continuousAt (Q.open_target.mem_nhds Hq)
    have hQp : Q.symm u = p := Q.left_inv hx
    have hcont : ContinuousAt (fun z => (Q.symm z).2) u := continuous_snd.continuousAt.comp hc
    have hpull : ∀ᶠ z in 𝓝 u,
        (torusWindow (liftCenter y.2)).symm (Q.symm z).2 =
        (torusWindow (liftCenter x.2)).symm (Q.symm z).2 + δ := by
      change Tendsto (fun z => (Q.symm z).2) (𝓝 u) (𝓝 (Q.symm u).2) at hcont
      rw [hQp] at hcont
      exact hδ.comp_tendsto hcont
    have ev : Tendsto (fun z : Coord 3 => z 0) (𝓝 u) (𝓝 u₀) := by
      rw [← U₀]
      exact (continuous_apply 0).continuousAt
    have hbase := hF.comp_tendsto ev
    have hsc := ev hscale
    filter_upwards [Q.open_target.mem_nhds Hq, hpull, hbase, hsc] with z hz hδz hFz hsz
    let r := Q.symm z
    have hr : r ∈ Q.source := Q.map_target hz
    have hr₀ : r.1 ∈ A.source := ((torusChart_source_iff _ _ _ _ _ r).mp hr).1
    have H₀ : z 0 = A r.1 := by
      rw [← Q.right_inv hz]
      exact liftedChart_base D x r
    have Hf : B r.1 = f (z 0) := by
      change B (A.symm (z 0)) = f (z 0) at hFz
      have hA : A.symm (z 0) = r.1 := by rw [H₀, A.left_inv hr₀]
      rwa [hA] at hFz
    let v := (torusWindow (liftCenter x.2)).symm r.2
    let V := fiberCoordinates (D.atInfinity x.1) (D.parameter x.1 (z 0)) v
    have hcoord : modelCoordinates (z 0, V) = z := by
      dsimp [V]
      rw [H₀]
      exact (torusChart_apply _ _ _ _ _ r).symm.trans (Q.right_inv hz)
    change R r = _
    unfold R liftedChart
    rw [torusChart_apply]
    change modelCoordinates (B r.1, fiberCoordinates (D.atInfinity y.1)
      (D.parameter y.1 (B r.1)) ((torusWindow (liftCenter y.2)).symm r.2)) = _
    rw [Hf, hδz, fiberCoordinates_add, hsz]
    have h1 := congrFun hcoord 1
    have h2 := congrFun hcoord 2
    change V.1 = z 1 at h1
    change V.2 = z 2 at h2
    ext i
    fin_cases i
    · rfl
    · change s (z 0) * V.1 + (transAdd (z 0)).1 = _
      rw [h1]
      rfl
    · change s (z 0) * V.2 + (transAdd (z 0)).2 = _
      rw [h2]
      rfl
  · simpa only [liftedChart_base] using hco
  · simpa only [liftedChart_base] using hspeed

noncomputable def liftBasePencil (D : BasePencil) : TorusChartData Candidate where
  chart := liftedChart D
  covers := liftedChart_covers D
  coefficient p z := D.coefficient p.1 (z 0)
  speed p z := D.speed p.1 (z 0)
  analytic_coefficient := by
    intro p z hz
    exact (D.coeff_analytic p.1 _ (liftedChart_image D p hz)).comp
      (g := D.coefficient p.1) (f := fun w : Coord 3 => w 0)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt z)
  analytic_speed := by
    intro p z hz
    exact (D.speed_analytic p.1 _ (liftedChart_image D p hz)).comp
      (g := D.speed p.1) (f := fun w : Coord 3 => w 0)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt z)
  coefficient_ne := fun p _ hz => D.coeff_ne p.1 _ (liftedChart_image D p hz)
  speed_ne := by
    obtain ⟨p, hp⟩ := D.speed_ne
    exact ⟨(p, 0), by rw [liftedChart_base]; exact hp⟩
  speed_zero := by
    obtain ⟨p, hp⟩ := D.speed_zero
    exact ⟨(p, 0), by rw [liftedChart_base]; exact hp⟩
  overlap := liftedChart_overlap D

theorem sameSheet_volume (y a b d : ℂ) (hy : y ≠ 0)
    (h : (y * b) * d = y * a) : a = b * d := by
  apply mul_left_cancel₀ hy
  simpa [mul_assoc] using h.symm

theorem invertedSheet_volume (x y a b d : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (y / x ^ 4 * b) * d = x⁻¹ ^ 2 * (y * a)) :
    a = b * (d * x⁻¹ ^ 2) := by
  have H := h
  field_simp [hx] at H
  field_simp
  linear_combination -H

theorem invertBoth_fiberCoordinates {x : ℂ} (hx : x ≠ 0) (w : Plane) :
    fiberCoordinates true x⁻¹ w = x⁻¹ • fiberCoordinates false x w ∧
    fiberCoordinates false x⁻¹ w = x⁻¹ • fiberCoordinates true x w := by
  constructor
  · exact twistInfinity_inv x hx w
  · change twist x⁻¹ w = x⁻¹ • twistInfinity x w
    have H := twistInfinity_inv x⁻¹ (inv_ne_zero hx) w
    rw [inv_inv] at H
    rw [H, smul_smul, inv_mul_cancel₀ hx, one_smul]

theorem chartGraphCoefficient {f : ℂ → ℂ}
    (c : OpenPartialHomeomorph (GraphCurve f (fun y => y ^ 2)) ℂ) (usesY : Bool)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hproj : ∀ p, c p = if usesY then p.1.2 else p.1.1)
    (ha : AnalyticOnNhd ℂ (fun z => (c.symm z).1) c.target)
    (hreg : ∀ p ∈ c.source, if usesY then deriv f p.1.1 ≠ 0 else p.1.2 ≠ 0) :
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a c.target ∧
      ∀ z ∈ c.target, a z ≠ 0 ∧
        deriv (fun u => (c.symm u).1.1) z = (c.symm z).1.2 * a z := by
  let x : ℂ → ℂ := fun z => (c.symm z).1.1
  let y : ℂ → ℂ := fun z => (c.symm z).1.2
  have hx (z : ℂ) (hz : z ∈ c.target) : AnalyticAt ℂ x z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (ha z hz)
  have hy (z : ℂ) (hz : z ∈ c.target) : AnalyticAt ℂ y z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (ha z hz)
  cases usesY
  · have hY (z : ℂ) (hz : z ∈ c.target) : y z ≠ 0 :=
      hreg _ (c.map_target hz)
    refine ⟨fun z => (y z)⁻¹, fun z hz => (hy z hz).inv (hY z hz), ?_⟩
    intro z hz
    refine ⟨inv_ne_zero (hY z hz), ?_⟩
    have H : x =ᶠ[𝓝 z] id := by
      filter_upwards [c.open_target.mem_nhds hz] with u hu
      exact (hproj _).symm.trans (c.right_inv hu)
    change deriv x z = y z * (y z)⁻¹
    rw [H.deriv_eq, (hasDerivAt_id z).deriv, mul_inv_cancel₀ (hY z hz)]
  · have hX (z : ℂ) (hz : z ∈ c.target) : deriv f (x z) ≠ 0 :=
      hreg _ (c.map_target hz)
    have hfa (z : ℂ) (hz : z ∈ c.target) : AnalyticAt ℂ (fun t => deriv f (x t)) z :=
      ((hf (x z)).deriv).comp (g := deriv f) (f := x) (hx z hz)
    refine ⟨fun z => 2 / deriv f (x z),
      fun z hz => analyticAt_const.div (hfa z hz) (hX z hz), ?_⟩
    intro z hz
    refine ⟨div_ne_zero (by norm_num) (hX z hz), ?_⟩
    have H : y =ᶠ[𝓝 z] id := by
      filter_upwards [c.open_target.mem_nhds hz] with u hu
      exact (hproj _).symm.trans (c.right_inv hu)
    have hY : deriv y z = 1 := H.deriv_eq.trans (hasDerivAt_id z).deriv
    have e : (fun t => y t ^ 2) = f ∘ x := funext (fun t => (c.symm t).property)
    have h := congrArg (fun k : ℂ → ℂ => deriv k z) e
    change deriv (fun t => y t ^ 2) z = deriv (f ∘ x) z at h
    rw [((hy z hz).differentiableAt.hasDerivAt.fun_pow 2).deriv,
      (((hf (x z)).differentiableAt.hasDerivAt).comp z (hx z hz).differentiableAt.hasDerivAt).deriv] at h
    norm_num [hY] at h
    change deriv x z = y z * (2 / deriv f (x z))
    field_simp [hX z hz]
    linear_combination -h

-- The affine and infinity equations describe the same curve where their first coordinates are nonzero.
abbrev sheetPoly : Bool → ℂ → ℂ
  | false => fun x => x ^ 7 - 1
  | true => fun x => x - x ^ 8

abbrev SheetCurve (b : Bool) := GraphCurve (sheetPoly b) (fun y => y ^ 2)

noncomputable def sheetEncode (b : Bool) : SheetCurve b → Base :=
  match b with
  | false => OnePoint.some
  | true => infinityIncl

theorem sheetPoly_analytic (b : Bool) (z : ℂ) : AnalyticAt ℂ (sheetPoly b) z := by
  cases b
  · exact (analyticAt_id.pow 7).sub analyticAt_const
  · exact analyticAt_id.sub (analyticAt_id.pow 8)

noncomputable def sheetChange (a b : Bool) (p : Plane) : Plane :=
  if a = b then p else (p.1⁻¹, p.2 / p.1 ^ 4)

theorem sheetChange_of_encode {a b : Bool} {p : SheetCurve a} {q : SheetCurve b}
    (h : sheetEncode a p = sheetEncode b q) :
    q.val = sheetChange a b p.val ∧ (a ≠ b → p.val.1 ≠ 0) := by
  cases a <;> cases b
  · have h' : p = q := OnePoint.coe_injective h
    subst q
    simp [sheetChange]
  · change OnePoint.some p = infinityIncl q at h
    by_cases hq : q.val.1 = 0
    · rw [infinityIncl, dif_pos hq] at h
      cases h
    · rw [infinityIncl, dif_neg hq] at h
      have h' : (p : Affine) = invertInfinity q hq := OnePoint.coe_injective h
      subst p
      have hh := invertInfinity_inv q hq
      constructor
      · exact (congrArg Subtype.val hh).symm
      · exact fun _ => inv_ne_zero hq
  · change infinityIncl p = OnePoint.some q at h
    by_cases hp : p.val.1 = 0
    · rw [infinityIncl, dif_pos hp] at h
      cases h
    · rw [infinityIncl, dif_neg hp] at h
      have h' : invertInfinity p hp = (q : Affine) := OnePoint.coe_injective h
      subst q
      exact ⟨rfl, fun _ => hp⟩
  · have h' : p = q := infinityIncl_inj h
    subst q
    simp [sheetChange]

def projectCurve (usesY : Bool) (p : Plane) : ℂ :=
  if usesY then p.2 else p.1

structure BasePatch where
  sheet : Bool
  usesY : Bool
  chart : OpenPartialHomeomorph Base ℂ
  lift : ℂ → SheetCurve sheet
  lift_analytic : AnalyticOnNhd ℂ (fun z => (lift z).val) chart.target
  encoded : ∀ z ∈ chart.target, sheetEncode sheet (lift z) = chart.symm z
  coordinate : ∀ z ∈ chart.target, projectCurve usesY (lift z).val = z
  y_ne : usesY = false → ∀ z ∈ chart.target, (lift z).val.2 ≠ 0
  coefficient : ℂ → ℂ
  coeff_analytic : AnalyticOnNhd ℂ coefficient chart.target
  coeff_ne : ∀ z ∈ chart.target, coefficient z ≠ 0
  coeff_deriv : ∀ z ∈ chart.target,
    deriv (fun w => (lift w).val.1) z = (lift z).val.2 * coefficient z

theorem basePatchFromGraph (b : Bool) (p : SheetCurve b)
    (hbranch : p.val.2 = 0 → deriv (sheetPoly b) p.val.1 ≠ 0)
    (e : OpenPartialHomeomorph (SheetCurve b) Base)
    (he : ∀ q ∈ e.source, e q = sheetEncode b q) (hp : p ∈ e.source) :
    ∃ P : BasePatch, P.sheet = b ∧ e p ∈ P.chart.source := by
  obtain ⟨c, usesY, hc, hco, hca, hr, _⟩ :=
    normalizedGraphLocal (sheetPoly b) p (sheetPoly_analytic b) hbranch
  obtain ⟨a, ha, hda⟩ := chartGraphCoefficient c usesY (sheetPoly_analytic b) hco hca hr
  let C := e.symm.trans c
  have ht (z : ℂ) (hz : z ∈ C.target) : z ∈ c.target ∧ c.symm z ∈ e.source := by
    exact hz
  let P : BasePatch :=
    { sheet := b
      usesY := usesY
      chart := C
      lift := c.symm
      lift_analytic := fun z hz => hca z (ht z hz).1
      encoded := fun z hz => (he (c.symm z) (ht z hz).2).symm
      coordinate := fun z hz => (hco (c.symm z)).symm.trans (c.right_inv (ht z hz).1)
      y_ne := by
        intro h z hz
        simpa only [h, Bool.false_eq_true, if_false] using hr _ (c.map_target (ht z hz).1)
      coefficient := a
      coeff_analytic := fun z hz => ha z (ht z hz).1
      coeff_ne := fun z hz => (hda z (ht z hz).1).1
      coeff_deriv := fun z hz => (hda z (ht z hz).1).2 }
  refine ⟨P, rfl, ?_⟩
  change e p ∈ C.source
  refine ⟨e.map_source hp, ?_⟩
  change e.symm (e p) ∈ c.source
  rwa [e.left_inv hp]

def infinityOpenPoint : InfinityOpen :=
  ⟨infinityPoint, by norm_num [infinityPoint]⟩

def sheetAt : Base → Bool
  | OnePoint.infty => true
  | OnePoint.some _ => false

theorem existsBasePatch (p : Base) :
    ∃ P : BasePatch, P.sheet = sheetAt p ∧
      p ∈ P.chart.source := by
  cases p with
  | some p =>
    letI : Nonempty Affine := ⟨p⟩
    let e := IsOpenEmbedding.toOpenPartialHomeomorph (OnePoint.some : Affine → Base)
      OnePoint.isOpenEmbedding_coe
    have hp : p ∈ e.source := by simp [e, IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact basePatchFromGraph false p (affineBranchCondition p) e (fun _ _ => rfl) hp
  | none =>
    letI : Nonempty InfinityOpen := ⟨infinityOpenPoint⟩
    let B := infinityOpenEmbedding.toOpenPartialHomeomorph infinityOpenMap
    have hop : IsOpen {q : NearInfinity | ‖q.1.1‖ < 1} :=
      isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const
    let N := IsOpenEmbedding.toOpenPartialHomeomorph (fun r : InfinityOpen => r.1)
      hop.isOpenEmbedding_subtypeVal
    let e := N.symm.trans B
    have Bsrc : infinityOpenPoint ∈ B.source := by
      simp [B, IsOpenEmbedding.toOpenPartialHomeomorph_source]
    have Nsrc : infinityOpenPoint ∈ N.source := by
      simp [N, IsOpenEmbedding.toOpenPartialHomeomorph_source]
    have hn (r : NearInfinity) (hr : r ∈ N.target) : e r = infinityIncl r := by
      change infinityIncl (N.symm r).1 = infinityIncl r
      exact congrArg infinityIncl (N.right_inv hr)
    have hq : infinityPoint ∈ e.source := by
      change N infinityOpenPoint ∈ (N.symm.trans B).source
      exact ⟨N.map_source Nsrc, (N.left_inv Nsrc).symm ▸ Bsrc⟩
    have he : e infinityPoint = OnePoint.infty := by
      rw [hn _ hq.1]
      simp [infinityIncl, infinityPoint]
    obtain ⟨P, hP, hp⟩ := basePatchFromGraph true infinityPoint
      (fun _ => infinityBranchCondition) e (fun r hr => hn r hr.1) hq
    change e infinityPoint ∈ P.chart.source at hp
    refine ⟨P, hP, ?_⟩
    change (OnePoint.infty : Base) ∈ P.chart.source
    exact he ▸ hp

abbrev BasePatch.parameter (P : BasePatch) (z : ℂ) : ℂ := (P.lift z).val.1

abbrev BasePatch.ordinate (P : BasePatch) (z : ℂ) : ℂ := (P.lift z).val.2

-- Inversion changes the sign of the normalized differential before the fiber determinant.
noncomputable def BasePatch.volume (P : BasePatch) (z : ℂ) : ℂ :=
  if P.sheet then -P.coefficient z else P.coefficient z

noncomputable def BasePatch.speed (P : BasePatch) (z : ℂ) : ℂ :=
  if P.sheet then P.parameter z else 1

theorem BasePatch.parameter_analytic (P : BasePatch) :
    AnalyticOnNhd ℂ P.parameter P.chart.target :=
  fun z hz => ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (P.lift_analytic z hz)

theorem BasePatch.ordinate_analytic (P : BasePatch) :
    AnalyticOnNhd ℂ P.ordinate P.chart.target :=
  fun z hz => ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (P.lift_analytic z hz)

theorem BasePatch.volume_analytic (P : BasePatch) :
    AnalyticOnNhd ℂ P.volume P.chart.target := by
  intro z hz
  cases h : P.sheet
  · have he : P.volume = P.coefficient := by
      funext w
      simp [BasePatch.volume, h]
    rw [he]
    exact P.coeff_analytic z hz
  · have he : P.volume = fun w => -P.coefficient w := by
      funext w
      simp [BasePatch.volume, h]
    rw [he]
    exact (P.coeff_analytic z hz).neg

theorem BasePatch.volume_ne (P : BasePatch) (z : ℂ) (hz : z ∈ P.chart.target) :
    P.volume z ≠ 0 := by
  cases h : P.sheet <;> simpa [BasePatch.volume, h] using P.coeff_ne z hz

theorem BasePatch.speed_analytic (P : BasePatch) :
    AnalyticOnNhd ℂ P.speed P.chart.target := by
  intro z hz
  cases h : P.sheet
  · have he : P.speed = fun _ => 1 := by
      funext w
      simp [BasePatch.speed, h]
    rw [he]
    exact analyticAt_const
  · have he : P.speed = P.parameter := by
      funext w
      simp [BasePatch.speed, h]
    rw [he]
    exact P.parameter_analytic z hz

theorem projectCurve_analytic (usesY : Bool) {g : ℂ → Plane} {z : ℂ}
    (h : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => projectCurve usesY (g w)) z := by
  cases usesY
  · exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h
  · exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h

theorem BasePatch.ordinate_eventually_ne (P : BasePatch) {z : ℂ}
    (hz : z ∈ P.chart.target) : ∀ᶠ w in 𝓝[≠] z, P.ordinate w ≠ 0 := by
  by_cases hn : P.ordinate z = 0
  · have hy : P.usesY = true := by
      cases h : P.usesY
      · exact False.elim (P.y_ne h z hz hn)
      · rfl
    have hz0 : z = 0 := by
      have hh := P.coordinate z hz
      simpa [projectCurve, hy, BasePatch.ordinate, hn] using hh.symm
    have hne : ∀ᶠ w in 𝓝[≠] z, w ∈ ({z} : Set ℂ)ᶜ := eventually_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (P.chart.open_target.mem_nhds hz), hne] with w hw hwne
    have hh := P.coordinate w hw
    have hw' : P.ordinate w = w := by simpa [projectCurve, hy] using hh
    rw [hw', ← hz0]
    exact hwne
  · exact nhdsWithin_le_nhds ((P.ordinate_analytic z hz).continuousAt.eventually_ne hn)

theorem basePatchOverlap (A B : BasePatch) (p : Base)
    (hpA : p ∈ A.chart.source) (hpB : p ∈ B.chart.source) :
    ∃ f s : ℂ → ℂ,
      let u := A.chart p
      let v := B.chart p
      AnalyticAt ℂ f u ∧ AnalyticAt ℂ s u ∧
        ((B.chart ∘ A.chart.symm) =ᶠ[𝓝 u] f) ∧
        (∀ᶠ z in 𝓝 u, ∀ h : Plane,
          fiberCoordinates B.sheet (B.parameter (f z)) h =
            s z • fiberCoordinates A.sheet (A.parameter z) h) ∧
        A.volume u = B.volume v * (deriv f u * s u ^ 2) ∧
        B.speed v = s u * A.speed u := by
  let U := (A.chart.symm.trans B.chart).source
  let u := A.chart p
  let v := B.chart p
  let g : ℂ → Plane := fun z => sheetChange A.sheet B.sheet (A.lift z).val
  let f : ℂ → ℂ := fun z => projectCurve B.usesY (g z)
  let s : ℂ → ℂ := fun z => if A.sheet = B.sheet then 1 else (A.parameter z)⁻¹
  have hU : IsOpen U := (A.chart.symm.trans B.chart).open_source
  have hu : u ∈ U := by
    refine ⟨A.chart.map_source hpA, ?_⟩
    change A.chart.symm (A.chart p) ∈ B.chart.source
    rwa [A.chart.left_inv hpA]
  have hA {z : ℂ} (hz : z ∈ U) : z ∈ A.chart.target := hz.1
  have hB {z : ℂ} (hz : z ∈ U) : B.chart (A.chart.symm z) ∈ B.chart.target :=
    B.chart.map_source hz.2
  have hpair {z : ℂ} (hz : z ∈ U) :
      (B.lift (B.chart (A.chart.symm z))).val = g z ∧
        (A.sheet ≠ B.sheet → A.parameter z ≠ 0) := by
    apply sheetChange_of_encode
    have hz' : A.chart.symm z ∈ B.chart.source := hz.2
    rw [A.encoded z (hA hz), B.encoded _ (hB hz), B.chart.left_inv hz']
  have hf_eq {z : ℂ} (hz : z ∈ U) : B.chart (A.chart.symm z) = f z := by
    have h := B.coordinate _ (hB hz)
    rw [(hpair hz).1] at h
    exact h.symm
  have hBf {z : ℂ} (hz : z ∈ U) : f z ∈ B.chart.target := hf_eq hz ▸ hB hz
  have hpairf {z : ℂ} (hz : z ∈ U) : (B.lift (f z)).val = g z :=
    hf_eq hz ▸ (hpair hz).1
  have hfu : f u = v := by
    rw [← hf_eq hu]
    change B.chart (A.chart.symm (A.chart p)) = B.chart p
    rw [A.chart.left_inv hpA]
  have han {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ f z ∧ AnalyticAt ℂ s z := by
    by_cases h : A.sheet = B.sheet
    · have hag : AnalyticAt ℂ g z := by
        simpa [g, sheetChange, h] using A.lift_analytic z (hA hz)
      exact ⟨projectCurve_analytic _ hag, by simp only [s, h, if_true]; exact analyticAt_const⟩
    · have hx := A.parameter_analytic z (hA hz)
      have hy := A.ordinate_analytic z (hA hz)
      have hn := (hpair hz).2 h
      have hh : AnalyticAt ℂ (fun w => (A.parameter w)⁻¹) z := hx.inv hn
      have hd : AnalyticAt ℂ (fun w => A.ordinate w / A.parameter w ^ 4) z :=
        hy.div (hx.pow 4) (pow_ne_zero _ hn)
      have hag : AnalyticAt ℂ g z := by
        have hg : g = fun w => ((A.parameter w)⁻¹, A.ordinate w / A.parameter w ^ 4) := by
          funext w
          simp only [g, sheetChange, h, if_false]
        rw [hg]
        exact hh.prod hd
      have hs : s = fun w => (A.parameter w)⁻¹ := by
        funext w
        simp [s, h]
      exact ⟨projectCurve_analytic _ hag, hs.symm ▸ hh⟩
  have hscale {z : ℂ} (hz : z ∈ U) (w : Plane) :
      fiberCoordinates B.sheet (B.parameter (f z)) w =
        s z • fiberCoordinates A.sheet (A.parameter z) w := by
    have H := congrArg Prod.fst (hpairf hz)
    change B.parameter (f z) = (g z).1 at H
    rw [H]
    by_cases h : A.sheet = B.sheet
    · simp [g, sheetChange, s, h]
    · have hh := invertBoth_fiberCoordinates ((hpair hz).2 h) w
      cases hA : A.sheet <;> cases hB : B.sheet
      · exact False.elim (h (hA.trans hB.symm))
      · simpa [g, sheetChange, s, h, hA, hB] using hh.1
      · simpa [g, sheetChange, s, h, hA, hB] using hh.2
      · exact False.elim (h (hA.trans hB.symm))
  have hsLaw : B.speed (f u) = s u * A.speed u := by
    have H := congrArg Prod.fst (hpairf hu)
    change B.parameter (f u) = (g u).1 at H
    by_cases h : A.sheet = B.sheet
    · simp [BasePatch.speed, s, h, H, g, sheetChange]
    · have hn := (hpair hu).2 h
      cases hA : A.sheet <;> cases hB : B.sheet
      · exact False.elim (h (hA.trans hB.symm))
      · simp [BasePatch.speed, s, hA, hB, H, g, sheetChange]
      · simp [BasePatch.speed, s, hA, hB, hn]
      · exact False.elim (h (hA.trans hB.symm))
  have hvol {z : ℂ} (hz : z ∈ U) (hy : A.ordinate z ≠ 0) :
      A.volume z = B.volume (f z) * (deriv f z * s z ^ 2) := by
    have hcong : (B.parameter ∘ f) =ᶠ[𝓝 z] fun t => (g t).1 := by
      filter_upwards [hU.mem_nhds hz] with t ht
      exact congrArg Prod.fst (hpairf ht)
    have hcomp := ((B.parameter_analytic _ (hBf hz)).differentiableAt.hasDerivAt).comp z
      (han hz).1.differentiableAt.hasDerivAt
    have hd := hcong.deriv_eq
    rw [hcomp.deriv, B.coeff_deriv _ (hBf hz)] at hd
    change (B.ordinate (f z) * B.coefficient (f z)) * deriv f z =
      deriv (fun t => (g t).1) z at hd
    have Hy := congrArg Prod.snd (hpairf hz)
    change B.ordinate (f z) = (g z).2 at Hy
    by_cases h : A.sheet = B.sheet
    · have hg : (fun t => (g t).1) = A.parameter := by
        funext t
        simp [g, sheetChange, h]
      rw [hg, A.coeff_deriv z (hA hz)] at hd
      rw [show (g z).2 = A.ordinate z by simp [g, sheetChange, h]] at Hy
      rw [Hy] at hd
      have hh := sameSheet_volume _ _ _ _ hy hd
      have hs : s z = 1 := if_pos h
      rw [hs, one_pow, mul_one, BasePatch.volume, BasePatch.volume, ← h, hh]
      cases ha : A.sheet <;> simp [neg_mul]
    · have hn := (hpair hz).2 h
      have hg : (fun t => (g t).1) = fun t => (A.parameter t)⁻¹ := by
        funext t
        simp [g, sheetChange, h]
      have hInv : HasDerivAt (fun t => (A.parameter t)⁻¹)
          (-(deriv A.parameter z) / A.parameter z ^ 2) z :=
        ((A.parameter_analytic z (hA hz)).differentiableAt.hasDerivAt).inv hn
      rw [hg, hInv.deriv, A.coeff_deriv z (hA hz)] at hd
      rw [show (g z).2 = A.ordinate z / A.parameter z ^ 4 by simp [g, sheetChange, h]] at Hy
      rw [Hy] at hd
      have H : (A.ordinate z / A.parameter z ^ 4 * B.coefficient (f z)) * deriv f z =
          (A.parameter z)⁻¹ ^ 2 * (A.ordinate z * -A.coefficient z) := by
        convert hd using 1 <;> simp [div_eq_mul_inv, inv_pow] <;> ring
      have hv := invertedSheet_volume _ _ _ _ _ hn hy H
      cases hA : A.sheet <;> cases hB : B.sheet
      · exact False.elim (h (hA.trans hB.symm))
      · simp [BasePatch.volume, hA, hB, s, h, neg_mul]
        linear_combination -hv
      · simpa [BasePatch.volume, hA, hB, s, h] using hv
      · exact False.elim (h (hA.trans hB.symm))
  -- The identity away from the branch point extends by continuity in the punctured neighborhood.
  have hVolEq : A.volume u = B.volume (f u) * (deriv f u * s u ^ 2) := by
    have hl := (A.volume_analytic u (hA hu)).continuousAt
    have hr := (((B.volume_analytic _ (hBf hu)).comp (han hu).1).mul
      ((han hu).1.deriv.mul ((han hu).2.pow 2))).continuousAt
    have he : A.volume =ᶠ[𝓝[≠] u] fun z => B.volume (f z) * (deriv f z * s z ^ 2) := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hu),
        A.ordinate_eventually_ne (hA hu)] with z hz hne
      exact hvol hz hne
    exact tendsto_nhds_unique
      (hl.tendsto.mono_left nhdsWithin_le_nhds)
      ((hr.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  refine ⟨f, s, (han hu).1, (han hu).2, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hu] with z hz
    exact hf_eq hz
  · filter_upwards [hU.mem_nhds hu] with z hz
    exact hscale hz
  · rwa [hfu] at hVolEq
  · rwa [hfu] at hsLaw

theorem sheetEncode_infty {b : Bool} (q : SheetCurve b)
    (h : sheetEncode b q = OnePoint.infty) : q.val.1 = 0 := by
  cases b
  · cases h
  · change infinityIncl q = OnePoint.infty at h
    by_contra hq
    rw [infinityIncl, dif_neg hq] at h
    cases h

noncomputable def hyperellipticPencil : BasePencil := by
  let P : Base → BasePatch := fun p => (existsBasePatch p).choose
  have hc (p : Base) : p ∈ (P p).chart.source := (existsBasePatch p).choose_spec.2
  have hs (p : Base) : (P p).sheet = sheetAt p := (existsBasePatch p).choose_spec.1
  refine
    { chart := fun p => (P p).chart
      covers := hc
      atInfinity := fun p => (P p).sheet
      parameter := fun p => (P p).parameter
      coefficient := fun p => (P p).volume
      speed := fun p => (P p).speed
      parm_analytic := fun p => (P p).parameter_analytic
      coeff_analytic := fun p => (P p).volume_analytic
      speed_analytic := fun p => (P p).speed_analytic
      coeff_ne := fun p => (P p).volume_ne
      speed_ne := ?_
      speed_zero := ?_
      overlap := fun x y p => basePatchOverlap (P x) (P y) p }
  · let q : Affine := ⟨(1, 0), by change (0 : ℂ) ^ 2 = 1 ^ 7 - 1; norm_num⟩
    let p : Base := OnePoint.some q
    refine ⟨p, ?_⟩
    simp [BasePatch.speed, hs p, p, sheetAt]
  · let p : Base := OnePoint.infty
    let z := (P p).chart p
    have H := (P p).encoded z ((P p).chart.map_source (hc p))
    have hr : (P p).chart.symm z = OnePoint.infty := (P p).chart.left_inv (hc p)
    rw [hr] at H
    have hx : (P p).parameter z = 0 := sheetEncode_infty _ H
    refine ⟨p, ?_⟩
    change (P p).speed z = 0
    simp [BasePatch.speed, hs p, p, sheetAt, hx]

end MOTori

open MOTori in
theorem OMA.solution : @OMA.S_mo_230655.claim :=
  solveFromTorusCharts (liftBasePencil hyperellipticPencil)
