import OMAStatements.S_mo_141131
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Mo141131
universe u v
variable {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X]

theorem real_ae_constant (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul G X ν]
    (f : X → ℝ) (hf : Measurable f)
    (hinv : ∀ g : G, (fun x => f (g • x)) =ᵐ[ν] f) :
    ∃ c : ℝ, f =ᵐ[ν] fun _ => c := by
  have ha (r : ℚ) : ∃ b : Prop, ∀ᵐ x ∂ν, (f x < (r : ℝ)) = b := by
    let s : Set X := f ⁻¹' Iio (r : ℝ)
    apply eventuallyConst_iff_exists_eventuallyEq.mp
    apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (s := s)
      (hf measurableSet_Iio)
    intro g
    filter_upwards [hinv g] with x hx
    show (f (g • x) < (r : ℝ)) = (f x < (r : ℝ))
    rw [hx]
  choose b hb using ha
  have hall := ae_all_iff.mpr hb
  obtain ⟨x₀, hx₀⟩ := hall.exists
  refine ⟨f x₀, ?_⟩
  filter_upwards [hall] with x hx
  have he (r : ℚ) : (f x < (r : ℝ)) ↔ f x₀ < (r : ℝ) :=
    Iff.of_eq ((hx r).trans (hx₀ r).symm)
  rcases lt_trichotomy (f x) (f x₀) with h | h | h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hr'.le ((he r).mp hr)).elim
  · exact h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hr'.le ((he r).mpr hr)).elim

theorem measure_averages (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul G X ν]
    (A : Set X) (hA : MeasurableSet A) :
    ∃ f : ℕ → X → ℝ,
      (∀ n, Measurable (f n)) ∧ (∀ n x, ‖f n x‖ ≤ 1) ∧
      (∀ (ρ : Measure X), IsProbabilityMeasure ρ → SMulInvariantMeasure G X ρ →
        ∀ n, (∫ x, f n x ∂ρ) = (ρ A).toReal) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 ((ν A).toReal)) := by
  classical
  -- Minimize the L² norm while retaining representatives with the right integral
  -- for every invariant probability measure.
  let V := Lp ℝ 2 ν
  let good (f : X → ℝ) : Prop :=
    Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
    ∀ (ρ : Measure X), IsProbabilityMeasure ρ → SMulInvariantMeasure G X ρ →
      (∫ x, f x ∂ρ) = (ρ A).toReal
  let C : Set V := {w | ∃ f : X → ℝ, good f ∧ (w : X → ℝ) =ᵐ[ν] f}
  have integrable_good (f : X → ℝ) (hf : good f) (ρ : Measure X)
      [IsProbabilityMeasure ρ] : Integrable f ρ :=
    (integrable_const (1 : ℝ)).mono' hf.1.aestronglyMeasurable
      (Eventually.of_forall hf.2.1)
  have hCne : C.Nonempty := by
    let f : X → ℝ := A.indicator fun _ => 1
    have hm : MemLp f 2 ν := (memLp_const (1 : ℝ)).indicator hA
    refine ⟨hm.toLp f, f, ⟨measurable_const.indicator hA, ?_, ?_⟩, hm.coeFn_toLp⟩
    · intro x
      by_cases hx : x ∈ A <;> simp [f, hx]
    · intro ρ hp hi
      simp [f, integral_indicator hA, measureReal_def]
  have hC : Convex ℝ C := by
    intro w hw z hz a b ha hb hab
    obtain ⟨f, hf, hwf⟩ := hw
    obtain ⟨g, hg, hzg⟩ := hz
    refine ⟨fun x => a * f x + b * g x,
      ⟨(measurable_const.mul hf.1).add (measurable_const.mul hg.1), ?_, ?_⟩, ?_⟩
    · intro x
      calc
        ‖a * f x + b * g x‖ ≤ ‖a * f x‖ + ‖b * g x‖ := norm_add_le _ _
        _ ≤ a * 1 + b * 1 := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          gcongr
          · exact hf.2.1 x
          · exact hg.2.1 x
        _ = 1 := by simpa using hab
    · intro ρ hp hi
      letI := hp
      change (∫ x, ((a • f) x + (b • g) x) ∂ρ) = _
      rw [integral_add ((integrable_good f hf ρ).smul _) ((integrable_good g hg ρ).smul _)]
      change (∫ x, a • f x ∂ρ) + (∫ x, b • g x ∂ρ) = _
      rw [integral_smul, integral_smul, hf.2.2 ρ hp hi, hg.2.2 ρ hp hi]
      change a * (ρ A).toReal + b * (ρ A).toReal = (ρ A).toReal
      rw [← add_mul, hab, one_mul]
    · filter_upwards [Lp.coeFn_add (a • w) (b • z), Lp.coeFn_smul a w,
        Lp.coeFn_smul b z, hwf, hzg] with x h₁ h₂ h₃ h₄ h₅
      change _ = a • f x + b • g x
      rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, h₅]
  have P (g : G) := measurePreserving_smul g ν
  let T (g : G) : V →ₗᵢ[ℝ] V := Lp.compMeasurePreservingₗᵢ ℝ _ (P g)
  have hT (g : G) (w : V) :
      (T g w : X → ℝ) =ᵐ[ν] fun x => w (g • x) :=
    Lp.coeFn_compMeasurePreserving w (P g)
  have hTC (g : G) : MapsTo (T g) C C := by
    intro w hw
    obtain ⟨f, hf, hwf⟩ := hw
    refine ⟨fun x => f (g • x), ⟨hf.1.comp (P g).measurable,
      fun x => hf.2.1 (g • x), ?_⟩, (hT g w).trans ((P g).quasiMeasurePreserving.ae hwf)⟩
    intro ρ hp hi
    letI := hi
    rw [(measurePreserving_smul g ρ).integral_comp (MeasurableEquiv.smul g).measurableEmbedding f,
      hf.2.2 ρ hp hi]
  have hcl := hC.closure
  obtain ⟨w, hw, hwmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex (K := closure C)
      (hCne.mono subset_closure) isClosed_closure.isComplete hcl (0 : V)
  have hmin (z : V) (hz : z ∈ closure C) : ‖w‖ ≤ ‖z‖ := by
    have hlo : BddBelow (range fun y : closure C => ‖(0 : V) - (y : V)‖) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
    simpa using hwmin.le.trans (ciInf_le hlo (⟨z, hz⟩ : closure C))
  have huniq (z : V) (hz : z ∈ closure C) (hn : ‖z‖ = ‖w‖) : z = w := by
    have hmid : (1 / 2 : ℝ) • (z + w) ∈ closure C := by
      rw [smul_add]
      exact hcl hz hw (by norm_num) (by norm_num) (by norm_num)
    have hm := hmin _ hmid
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
    have he := parallelogram_law_with_norm ℝ z w
    have hs : 4 * ‖w‖ ^ 2 ≤ ‖z + w‖ ^ 2 := by
      have hh : 2 * ‖w‖ ≤ ‖z + w‖ := by linarith
      nlinarith [sq_le_sq' (show -(‖z + w‖) ≤ 2 * ‖w‖ by linarith [norm_nonneg (z + w), norm_nonneg w]) hh]
    have hz' : ‖z - w‖ = 0 := by
      rw [hn] at he
      nlinarith [sq_nonneg ‖z - w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz')
  have hfix (g : G) : T g w = w :=
    huniq _ ((hTC g).closure (T g).continuous hw) ((T g).norm_map w)
  have hwm := Lp.aestronglyMeasurable w
  let f₀ := hwm.mk w
  have hf₀ : Measurable f₀ := hwm.stronglyMeasurable_mk.measurable
  have he₀ : (w : X → ℝ) =ᵐ[ν] f₀ := hwm.ae_eq_mk
  obtain ⟨c, hc⟩ := real_ae_constant (G := G) ν f₀ hf₀ (by
    intro g
    have hcomp : (fun x => w (g • x)) =ᵐ[ν] (fun x => f₀ (g • x)) :=
      (P g).quasiMeasurePreserving.ae he₀
    refine hcomp.symm.trans ?_
    have h := hT g w
    rw [hfix] at h
    exact h.symm.trans he₀)
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hw
  choose f hf hzf using hz
  have hm := tendstoInMeasure_of_tendsto_Lp hzlim
  have hm' : TendstoInMeasure ν f atTop (w : X → ℝ) :=
    hm.congr hzf EventuallyEq.rfl
  obtain ⟨ns, _, hns⟩ := hm'.exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => f (ns n) x) atTop (𝓝 c) := by
    filter_upwards [hns, he₀.trans hc] with x h₁ h₂
    simpa only [Pi.zero_apply, h₂] using h₁
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n => f (ns n))
    (f := fun _ => c) (fun _ => 1)
    (fun n => (hf (ns n)).1.aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall (hf (ns n)).2.1) hlim
  have hint : ∀ n, (∫ x, f (ns n) x ∂ν) = (ν A).toReal :=
    fun n => (hf (ns n)).2.2 ν inferInstance inferInstance
  have hc' : (ν A).toReal = c := by
    have hconst : Tendsto (fun _ : ℕ => (ν A).toReal) atTop (𝓝 ((ν A).toReal)) :=
      tendsto_const_nhds
    apply tendsto_nhds_unique hconst
    simpa only [hint, integral_const, probReal_univ, one_smul] using hd
  refine ⟨fun n => f (ns n), fun n => (hf (ns n)).1, fun n => (hf (ns n)).2.1,
    fun ρ hp hi n => (hf (ns n)).2.2 ρ hp hi, ?_⟩
  rwa [hc']

end OMA.Mo141131

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Mo141131
universe u v

-- Borel sets invariant under a dense subgroup are constant on a comeager set.
theorem residual_const_of_dense_invariance {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [BaireSpace K] [MeasurableSpace K] [BorelSpace K]
    (D : Subgroup K) (hD : Dense (D : Set K)) {s : Set K} (hs : MeasurableSet s)
    (hi : ∀ d ∈ D, ∀ k, (k * d ∈ s) ↔ k ∈ s) :
    ∃ b : Prop, ∀ᶠ k in residual K, (k ∈ s) = b := by
  obtain ⟨U, hU, he⟩ := hs.residualEq_isOpen
  by_cases hn : U.Nonempty
  · obtain ⟨a, ha⟩ := hn
    have hr (d : K) (hd : d ∈ D) :
        (fun k => k * d) ⁻¹' U ⊆ closure U := by
      have htd := tendsto_residual_of_isOpenMap
        (Homeomorph.mulRight d).continuous (Homeomorph.mulRight d).isOpenMap
      have hc : ∀ᶠ k in residual K, (k * d ∈ s) = (k * d ∈ U) :=
        htd.eventually he
      have heq : ∀ᶠ k in residual K, (k * d ∈ U) = (k ∈ U) := by
        filter_upwards [hc, he] with k hk hk'
        exact hk.symm.trans ((propext (hi d hd k)).trans hk')
      have hV : IsOpen (((fun k => k * d) ⁻¹' U) \ closure U) :=
        (hU.preimage (Homeomorph.mulRight d).continuous).sdiff isClosed_closure
      intro k hk
      by_contra hkn
      obtain ⟨p, hp⟩ := (dense_of_mem_residual heq).inter_open_nonempty _ hV
        ⟨k, hk, hkn⟩
      exact hp.1.2 (subset_closure ((Eq.mp hp.2) hp.1.1))
    have hall : Dense U := by
      intro k
      have hclosed : IsClosed ((fun d : K => a * d) ⁻¹' closure U) :=
        isClosed_closure.preimage (continuous_const.mul continuous_id)
      have hsub : (D : Set K) ⊆ (fun d : K => a * d) ⁻¹' closure U := by
        intro d hd
        apply hr d⁻¹ (D.inv_mem hd)
        change a * d * d⁻¹ ∈ U
        simpa [mul_assoc] using ha
      have hmem := closure_minimal hsub hclosed (hD (a⁻¹ * k))
      change a * (a⁻¹ * k) ∈ closure U at hmem
      simpa [← mul_assoc] using hmem
    refine ⟨True, ?_⟩
    filter_upwards [he, residual_of_dense_open hU hall] with k h₁ h₂
    exact h₁.trans (eq_true h₂)
  · refine ⟨False, ?_⟩
    filter_upwards [he] with k hk
    exact hk.trans (eq_false fun h => hn ⟨k, h⟩)

theorem measurable_action_closed_stabilizer {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    [MeasurableSMul₂ G X] (x : X) : IsClosed (MulAction.stabilizer G x : Set G) := by
  classical
  let H := MulAction.stabilizer G x
  let K := H.topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : LocallyCompactSpace K := H.isClosed_topologicalClosure.locallyCompactSpace
  let D := H.comap K.subtype
  have himg : (Subtype.val : K → G) '' (D : Set K) = (H : Set G) := by
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hg
      exact ⟨⟨g, H.le_topologicalClosure hg⟩, hg, rfl⟩
  have hD : Dense (D : Set K) := by
    intro k
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change (k : G) ∈ closure ((Subtype.val : K → G) '' (D : Set K))
    rw [himg]
    exact k.property
  let f (k : K) : X := (k : G) • x
  have hf : Measurable f := (continuous_subtype_val.measurable).smul measurable_const
  letI : Nonempty X := ⟨x⟩
  obtain ⟨y, hc⟩ := Filter.exists_eventuallyEq_const_of_forall_separating
    (l := residual K) (f := f) (MeasurableSet : Set X → Prop) (by
      intro A hA
      obtain ⟨b, hb⟩ := residual_const_of_dense_invariance D hD (hf hA) (by
        intro d hd k
        have hd' : (d : G) • x = x := hd
        change ((k : G) * (d : G)) • x ∈ A ↔ _
        rw [mul_smul, hd']
        rfl)
      by_cases h : b
      · left
        filter_upwards [hb] with k hk
        exact hk.mpr h
      · right
        filter_upwards [hb] with k hk
        exact fun h' => h (hk.mp h'))
  have hkH (k : K) : (k : G) ∈ H := by
    have ht := tendsto_residual_of_isOpenMap
      (Homeomorph.mulRight k).continuous (Homeomorph.mulRight k).isOpenMap
    have hp : ∀ᶠ p in residual K, f (p * k) = y := ht.eventually hc
    obtain ⟨p, hp'⟩ := (dense_of_mem_residual (hp.and hc)).inter_open_nonempty univ
      isOpen_univ ⟨1, mem_univ _⟩
    obtain ⟨hp₁, hp₂⟩ := hp'.2
    change ((p : G) * (k : G)) • x = _ at hp₁
    have hpp : ((p : G) * (k : G)) • x = (p : G) • x := hp₁.trans hp₂.symm
    rw [mul_smul] at hpp
    have heq := congrArg (fun z : X => (p : G)⁻¹ • z) hpp
    change (k : G) • x = x
    simpa only [inv_smul_smul] using heq
  have he : (K : Set G) = (H : Set G) :=
    subset_antisymm (fun g hg => hkH ⟨g, hg⟩) H.le_topologicalClosure
  change IsClosed (H : Set G)
  rw [← he]
  exact H.isClosed_topologicalClosure

end OMA.Mo141131

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Mo141131
universe u v
theorem compact_standardBorel {T : Type u} [TopologicalSpace T] [T2Space T]
    [LocallyCompactSpace T] [SecondCountableTopology T] [MeasurableSpace T]
    [BorelSpace T] {K : Set T} (hK : IsCompact K) : StandardBorelSpace K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI := TopologicalSpace.metrizableSpaceMetric K
  letI : CompleteSpace K := inferInstance
  exact ⟨⟨inferInstance, inferInstance, PolishSpace.mk⟩⟩

theorem analytic_image_lcsc {T : Type u} [TopologicalSpace T] [T2Space T]
    [LocallyCompactSpace T] [SecondCountableTopology T] [MeasurableSpace T]
    [BorelSpace T] {Q : Type v} [TopologicalSpace Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q] {q : T → Q} (hq : Measurable q)
    {A : Set T} (hA : MeasurableSet A) : AnalyticSet (q '' A) := by
  let K := compactCovering T
  have he : q '' A = ⋃ n, (fun z : K n => q z) '' (Subtype.val ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact mem_iUnion.mpr ⟨n, ⟨⟨y, hn⟩, hy, rfl⟩⟩
    · intro hz
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hz
      exact ⟨y, hy, rfl⟩
  rw [he]
  refine AnalyticSet.iUnion fun n => ?_
  letI : StandardBorelSpace (K n) := compact_standardBorel (isCompact_compactCovering T n)
  exact (hA.preimage measurable_subtype_coe).analyticSet_image (hq.comp measurable_subtype_coe)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem invariant_orbit_measure {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableSMul₂ G X] (x : X)
    (hx : OMA.S_mo_141131.IsCofinite (MulAction.stabilizer G x)) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ SMulInvariantMeasure G X ρ ∧
      ∀ᵐ y ∂ρ, y ∈ MulAction.orbit G x := by
  classical
  let H := MulAction.stabilizer G x
  let Q := G ⧸ H
  let q : G → Q := QuotientGroup.mk
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : IsClosed (H : Set G) := measurable_action_closed_stabilizer x
  haveI : T2Space Q := inferInstance
  haveI : SecondCountableTopology Q := inferInstance
  have ho : IsOpenQuotientMap q := by
    apply QuotientGroup.isOpenQuotientMap_mk
  haveI : LocallyCompactSpace Q := ho.locallyCompactSpace
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  have hsurj : Function.Surjective q := (QuotientGroup.isQuotientMap_mk H).surjective
  -- Both the image of the saturated preimage and its complement are analytic.
  have hdesc (B : Set Q) (hB : MeasurableSet (q ⁻¹' B)) : MeasurableSet B := by
    have hc : MeasurableSet (q ⁻¹' Bᶜ) := hB.compl
    have ha := analytic_image_lcsc hq hB
    have hb := analytic_image_lcsc hq hc
    rw [hsurj.image_preimage] at ha hb
    exact ha.measurableSet_of_compl hb
  let f : Q → X := MulAction.ofQuotientStabilizer G x
  have hcomp : Measurable (f ∘ q) := by
    have he : f ∘ q = fun g : G => g • x := by
      funext g
      exact MulAction.ofQuotientStabilizer_mk G x g
    rw [he]
    exact measurable_id.smul measurable_const
  have hf : Measurable f := fun B hB => hdesc _ (hcomp hB)
  obtain ⟨ρ, hp, hi⟩ := hx
  letI := hp
  have hp' : IsProbabilityMeasure (Measure.map f ρ) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨Measure.map f ρ, hp', ?_, ?_⟩
  · constructor
    intro g B hB
    rw [Measure.map_apply hf (hB.preimage (measurable_const_smul g)), Measure.map_apply hf hB]
    have he : f ⁻¹' ((fun y : X => g • y) ⁻¹' B) =
        (fun z : Q => g • z) ⁻¹' (f ⁻¹' B) := by
      ext z
      have hsmul : f (g • z) = g • f z := by
        apply MulAction.ofQuotientStabilizer_smul
      change g • f z ∈ B ↔ f (g • z) ∈ B
      rw [hsmul]
    rw [he]
    exact hi.measure_preimage_smul g (hf hB)
  · have hr : range f = MulAction.orbit G x := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact MulAction.ofQuotientStabilizer_mem_orbit G x z
      · intro hy
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
        exact ⟨q g, MulAction.ofQuotientStabilizer_mk G x g⟩
    let K := compactCovering Q
    have hc : range f = ⋃ n, range (fun z : K n => f z) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨n, hn⟩ := exists_mem_compactCovering z
        exact mem_iUnion.mpr ⟨n, ⟨⟨z, hn⟩, rfl⟩⟩
      · intro hy
        obtain ⟨n, z, rfl⟩ := mem_iUnion.mp hy
        exact ⟨z, rfl⟩
    have hm : MeasurableSet (range f) := by
      rw [hc]
      refine MeasurableSet.iUnion fun n => ?_
      letI : StandardBorelSpace (K n) := compact_standardBorel (isCompact_compactCovering Q n)
      exact ((hf.comp measurable_subtype_coe).measurableEmbedding
        ((MulAction.injective_ofQuotientStabilizer G x).comp Subtype.val_injective)).measurableSet_range
    rw [← hr]
    exact (ae_map_iff hf.aemeasurable hm).2
      (Eventually.of_forall fun z => mem_range_self z)

end OMA.Mo141131

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.Mo141131
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem haar_almost_everywhere_swap {X : Type v} [MeasurableSpace X] (ν : Measure X)
    [SFinite ν] [MulAction G X] [MeasurableSMul₂ G X] [SMulInvariantMeasure G X ν]
    {s : Set X} (hs : MeasurableSet s) (hν : ∀ᵐ x ∂ν, x ∈ s) :
    ∀ᵐ x ∂ν, ∀ᵐ g ∂(Measure.haar : Measure G), g • x ∈ s := by
  let m : Measure G := Measure.haar
  have ht : MeasurableSet {z : G × X | z.1 • z.2 ∈ s} :=
    hs.preimage (measurable_fst.smul measurable_snd)
  have he : ∀ᵐ g ∂m, ∀ᵐ x ∂ν, g • x ∈ s :=
    Eventually.of_forall fun g => (measurePreserving_smul g ν).quasiMeasurePreserving.ae hν
  exact Measure.ae_ae_comm ht |>.mp he

theorem measure_orbit_full_of_haar {X : Type v} [MeasurableSpace X]
    [MulAction G X] [MeasurableSMul₂ G X]
    (x : X) (ρ : Measure X) [IsProbabilityMeasure ρ] [SMulInvariantMeasure G X ρ]
    (horbit : ∀ᵐ y ∂ρ, y ∈ MulAction.orbit G x)
    {s : Set X} (hs : MeasurableSet s)
    (hx : ∀ᵐ g ∂(Measure.haar : Measure G), g • x ∈ s) :
    ∀ᵐ y ∂ρ, y ∈ s := by
  let m : Measure G := Measure.haar
  have ht : MeasurableSet {z : G × X | z.1 • z.2 ∈ s} :=
    hs.preimage (measurable_fst.smul measurable_snd)
  have hxy : ∀ᵐ y ∂ρ, ∀ᵐ g ∂m, g • y ∈ s := by
    filter_upwards [horbit] with y hy
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    simpa only [smul_smul] using (quasiMeasurePreserving_mul_right m a).ae hx
  have hg : ∀ᵐ g ∂m, ∀ᵐ y ∂ρ, g • y ∈ s := (Measure.ae_ae_comm ht).mpr hxy
  obtain ⟨g, hg⟩ := hg.exists
  simpa only [smul_inv_smul] using
    (measurePreserving_smul g⁻¹ ρ).quasiMeasurePreserving.ae hg

end OMA.Mo141131

namespace OMA.Mo141131
universe u v
theorem eq_of_generic_functions {X : Type v} [MeasurableSpace X]
    (ν ρ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (A : Set X)
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n x, ‖f n x‖ ≤ 1)
    (havg : ∀ n, (∫ x, f n x ∂ρ) = (ρ A).toReal)
    (hlim : ∀ᵐ x ∂ρ, Tendsto (fun n => f n x) atTop (𝓝 ((ν A).toReal))) :
    ρ A = ν A := by
  have ht := tendsto_integral_of_dominated_convergence (μ := ρ) (F := f)
    (f := fun _ => (ν A).toReal) (fun _ => 1)
    (fun n => (hf n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall (hbound n)) hlim
  have he : (ρ A).toReal = (ν A).toReal := by
    have hconst : Tendsto (fun _ : ℕ => (ρ A).toReal) atTop (𝓝 ((ρ A).toReal)) :=
      tendsto_const_nhds
    apply tendsto_nhds_unique hconst
    simpa only [havg, integral_const, probReal_univ, one_smul] using ht
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ A) (measure_ne_top ν A) |>.mp he

variable {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X]
theorem generic_full_set [MeasurableSpace.CountablyGenerated X]
    (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul G X ν] :
    ∃ s : Set X, MeasurableSet s ∧ (∀ᵐ x ∂ν, x ∈ s) ∧
      ∀ (ρ : Measure X), IsProbabilityMeasure ρ → SMulInvariantMeasure G X ρ →
        (∀ᵐ x ∂ρ, x ∈ s) → ρ = ν := by
  classical
  let S := MeasurableSpace.countableGeneratingSet X
  have hS : S.Countable := MeasurableSpace.countable_countableGeneratingSet
  letI : Countable S := hS.to_subtype
  let sets (F : Finset S) : Set X := ⋂ a ∈ F, (a : Set X)
  let P := range sets
  have hP (A : P) : MeasurableSet (A : Set X) := by
    obtain ⟨F, hF⟩ := A.property
    rw [← hF]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      MeasurableSpace.measurableSet_countableGeneratingSet a.property
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom P := by
    apply le_antisymm
    · have hSgen : MeasurableSpace.generateFrom S = ‹MeasurableSpace X› :=
        MeasurableSpace.generateFrom_countableGeneratingSet
      rw [← hSgen]
      apply MeasurableSpace.generateFrom_mono
      intro A hA
      let a : S := ⟨A, hA⟩
      refine ⟨{a}, ?_⟩
      ext x
      change (x ∈ ⋂ b ∈ ({a} : Finset S), (b : Set X)) ↔ x ∈ A
      constructor
      · intro hx
        exact mem_iInter.mp (mem_iInter.mp hx a) (Finset.mem_singleton_self a)
      · intro hx
        apply mem_iInter.mpr
        intro b
        apply mem_iInter.mpr
        intro hb
        have hba := Finset.mem_singleton.mp hb
        subst b
        exact hx
    · apply MeasurableSpace.generateFrom_le
      exact fun A hA => hP ⟨A, hA⟩
  have hpi : IsPiSystem P := by
    rintro A ⟨F, rfl⟩ B ⟨H, rfl⟩ _
    refine ⟨F ∪ H, ?_⟩
    ext x
    simp [sets, or_imp, forall_and]
  have hall (A : P) := measure_averages (G := G) ν A.val (hP A)
  choose f hfm hfb hfa hfl using hall
  letI : Countable P := (countable_range sets).to_subtype
  have hfull := ae_all_iff.mpr hfl
  let N := {x : X | ¬ ∀ A : P, Tendsto (fun n => f A n x) atTop (𝓝 ((ν A.val).toReal))}
  have hnull : ν N = 0 := ae_iff.mp hfull
  obtain ⟨Z, hNZ, hZ, h0⟩ := exists_measurable_superset_of_null hnull
  refine ⟨Zᶜ, hZ.compl, ae_iff.mpr (by simpa using h0), ?_⟩
  intro ρ hp hi hρ
  letI := hp
  letI := hi
  have he (A : P) : ρ A.val = ν A.val := by
    refine eq_of_generic_functions ν ρ A.val (f A) (hfm A)
      (hfb A) (hfa A ρ hp hi) ?_
    filter_upwards [hρ] with x hx
    have hn : x ∉ N := fun h => hx (hNZ h)
    exact (not_not.mp hn) A
  have hU : (univ : Set X) ∈ P := ⟨∅, by simp [sets]⟩
  apply Measure.ext_of_generateFrom_of_cover_subset hgen hpi
    (T := {univ}) (singleton_subset_iff.mpr hU) (countable_singleton _)
    (by simp) (fun s _ => measure_ne_top ρ s)
  intro A hA
  exact he ⟨A, hA⟩

end OMA.Mo141131

theorem OMA.solution : type_of% @OMA.S_mo_141131.main := by
  classical
  intro G _ _ _ _ _ _
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  intro X _ _ ν _ _ _ hν hcof herg
  letI := hν
  letI := herg
  obtain ⟨s, hs, hfull, hunique⟩ := OMA.Mo141131.generic_full_set (G := G) ν
  obtain ⟨x, hxcof, hxfull⟩ := (hcof.and
    (OMA.Mo141131.haar_almost_everywhere_swap (G := G) ν hs hfull)).exists
  obtain ⟨ρ, hprob, hinv, horb⟩ := OMA.Mo141131.invariant_orbit_measure x hxcof
  letI := hprob
  letI := hinv
  have hρ := OMA.Mo141131.measure_orbit_full_of_haar x ρ horb hs hxfull
  have he : ρ = ν := hunique ρ hprob hinv hρ
  exact ⟨x, he ▸ horb⟩
