import OMAStatements.S_mo_389436

open Filter MeasureTheory
open scoped Topology ENNReal Manifold
open OMA.S_mo_389436

noncomputable def mo389436_radius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem mo389436_radius_pos (k : ℕ) : 0 < mo389436_radius k := by
  unfold mo389436_radius
  positivity

theorem mo389436_radius_tendsto :
    Tendsto mo389436_radius atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall mo389436_radius_pos⟩

noncomputable def mo389436_scale (k : ℕ) : ℝ := (k : ℝ) + 1

theorem mo389436_scale_ge_one (k : ℕ) : 1 ≤ mo389436_scale k := by
  exact le_add_of_nonneg_left (Nat.cast_nonneg k)

theorem mo389436_smooth_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] (K : Set E) (hK : IsCompact K) :
    ∃ (f : ℕ → E → ℝ) (C : Set E), IsCompact C ∧
      (∀ j, tsupport (f j) ⊆ C) ∧ (∀ j, ContDiff ℝ (⊤ : ENat) (f j)) ∧
      (∀ j, HasCompactSupport (f j)) ∧ (∀ j x, f j x ∈ Set.Icc 0 1) ∧
      (∀ x, Tendsto (fun j => f j x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x))) := by
  classical
  obtain ⟨δ, hδ, hCompactThickening⟩ := hK.exists_isCompact_cthickening
  let r : ℕ → ℝ := fun k => δ / mo389436_scale k
  have hrpos (k : ℕ) : 0 < r k :=
    div_pos hδ (lt_of_lt_of_le zero_lt_one (mo389436_scale_ge_one k))
  have hrle (k : ℕ) : r k ≤ δ := div_le_self hδ.le (mo389436_scale_ge_one k)
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mo389436_scale, one_div, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hCut (k : ℕ) : ∃ f : E → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      HasCompactSupport f ∧ tsupport f ⊆ Metric.cthickening δ K ∧ Set.range f ⊆ Set.Icc 0 1 ∧
      Function.support f = Metric.thickening (r k) K ∧ (∀ x ∈ K, f x = 1) := by
    obtain ⟨f, hf, hfr, hfs, hf1⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) (𝓘(ℝ, E))
        Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening (hrpos k) K)
    have hs : Function.support f ⊆ Metric.cthickening δ K := by
      rw [hfs]
      exact Metric.thickening_subset_cthickening_of_le (hrle k) K
    have hts : tsupport f ⊆ Metric.cthickening δ K :=
      closure_minimal hs Metric.isClosed_cthickening
    refine ⟨f, hf.contDiff, hCompactThickening.of_isClosed_subset isClosed_closure hts,
      hts, hfr, hfs, fun x hx => (hf1 x).mp hx⟩
  choose f hfcont hfcomp hfts hf01 hfsupp hf1 using hCut
  have hPt (x : E) :
      Tendsto (fun k => f k x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr (fun k => (hf1 k x hx).symm)
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hrt.eventually (gt_mem_nhds hε)] with k hk
      symm
      by_contra hfne
      have hxthick : x ∈ Metric.thickening (r k) K := by
        rw [← hfsupp k]
        exact hfne
      obtain ⟨y, hyK, hy⟩ := Metric.mem_thickening_iff.mp hxthick
      exact (hball (show y ∈ Metric.ball x ε from (dist_comm y x).trans_lt (hy.trans hk))) hyK
  exact ⟨f, _, hCompactThickening, hfts, hfcont, hfcomp, fun j x => hf01 j (Set.mem_range_self x), hPt⟩

theorem mo389436_compact_rect_null {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ProperSpace E] [ProperSpace F] [MeasurableSpace E] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] (ν : Measure E)
    (μ : VectorMeasure (E × F) ℝ) [IsFiniteMeasure μ.variation]
    (hWeak : ∀ ψ : F → ℝ, ContDiff ℝ (⊤ : ENat) ψ → HasCompactSupport ψ →
      ∃ w : E → ℝ, Integrable w ν ∧
        ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ENat) φ → HasCompactSupport φ →
          μ.integral (fun x => φ x.1 * ψ x.2) (ContinuousLinearMap.lsmul ℝ ℝ) =
            ∫ y, φ y * w y ∂ν)
    {K : Set (E)} (hK : IsCompact K) (hνK : ν K = 0)
    {L : Set (F)} (hL : IsCompact L) :
    μ (K ×ˢ L) = 0 := by
  classical
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨f, _, _, _, hf, hfs, hf01, hfl⟩ := mo389436_smooth_indicator K hK
  obtain ⟨g, _, _, _, hg, hgs, hg01, hgl⟩ := mo389436_smooth_indicator L hL
  let φK := K.indicator (fun _ => (1 : ℝ))
  have φKm : Measurable φK := measurable_const.indicator hK.measurableSet
  have φK01 (x) : φK x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ K <;> simp [φK, hx]
  have hKae : ∀ᵐ y ∂ν, y ∉ K := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hνK
  have hzero (i : ℕ) : μ.integral (fun x => φK x.1 * g i x.2) B = 0 := by
    obtain ⟨w, hw, hEq⟩ := hWeak (g i) (hg i) (hgs i)
    have hV : Tendsto (fun j => μ.integral (fun x => f j x.1 * g i x.2) B) atTop
        (𝓝 (μ.integral (fun x => φK x.1 * g i x.2) B)) :=
      VectorMeasure.tendsto_integral_of_dominated_convergence (μ := μ)
      (fun _ => (1 : ℝ))
      (fun j => (((hf j).continuous.measurable.comp measurable_fst).mul
        ((hg i).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
      (integrable_const 1) (fun j => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hfl x.1).mul tendsto_const_nhds)
    · have hL := tendsto_integral_of_dominated_convergence (μ := ν)
        (F := fun j y => f j y * w y) (f := fun y => φK y * w y)
        (fun y => ‖w y‖)
        (fun j => (hf j).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        hw.norm (fun j => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => (hfl y).mul tendsto_const_nhds)
      · have ht := integral_congr_ae (μ := ν) (f := fun y => φK y * w y)
            (g := fun _ => 0) ?_
        · simp only [integral_zero] at ht
          rw [ht] at hL
          have hV' : Tendsto (fun j => ∫ y, f j y * w y ∂ν) atTop
              (𝓝 (μ.integral (fun x => φK x.1 * g i x.2) B)) :=
            hV.congr fun j => hEq (f j) (hf j) (hfs j)
          exact tendsto_nhds_unique hV' hL
        · filter_upwards [hKae] with y hy
          simp [φK, hy]
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((Real.norm_of_nonneg (hf01 j y).1).trans_le (hf01 j y).2)
    · rw [norm_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul
        ((Real.norm_of_nonneg (hf01 j x.1).1).trans_le (hf01 j x.1).2)
        ((Real.norm_of_nonneg (hg01 i x.2).1).trans_le (hg01 i x.2).2)
        (norm_nonneg _) zero_le_one
  have hR (x : E × F) :
      φK x.1 * L.indicator (fun _ => (1 : ℝ)) x.2 =
        (K ×ˢ L).indicator (fun _ => (1 : ℝ)) x := by
    by_cases h1 : x.1 ∈ K <;> by_cases h2 : x.2 ∈ L <;>
      simp [φK, Set.mem_prod, h1, h2]
  have ht : Tendsto (fun j => μ.integral (fun x => φK x.1 * g j x.2) B) atTop
      (𝓝 (μ.integral ((K ×ˢ L).indicator (fun _ => (1 : ℝ))) B)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ => (1 : ℝ))
    (fun j => ((φKm.comp measurable_fst).mul
      ((hg j).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
    (integrable_const 1) (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => by
      rw [← hR x]
      exact tendsto_const_nhds.mul (hgl x.2))
  · change Tendsto (fun j => μ.integral (fun x => φK x.1 * g j x.2) B) atTop
      (𝓝 (μ.integral ((K ×ˢ L).indicator (fun _ => (1 : ℝ))) B)) at ht
    simp_rw [hzero] at ht
    have hz := tendsto_nhds_unique ht tendsto_const_nhds
    rw [VectorMeasure.integral_indicator_const 1 (hK.measurableSet.prod hL.measurableSet)] at hz
    simpa [B] using hz
  · rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul
      ((Real.norm_of_nonneg (φK01 x.1).1).trans_le (φK01 x.1).2)
      ((Real.norm_of_nonneg (hg01 j x.2).1).trans_le (hg01 j x.2).2)
      (norm_nonneg _) zero_le_one


theorem mo389436_extend_image_null {P X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [ProperSpace X] (μ : VectorMeasure P ℝ)
    [IsFiniteMeasure μ.variation] (g : P → X) (hg : Measurable g)
    {T : Set P} (hT : MeasurableSet T) {S : Set X} (hS : MeasurableSet S)
    (h0 : ∀ K ⊆ S, IsCompact K → μ ((g ⁻¹' K) ∩ T) = 0) :
    μ ((g ⁻¹' S) ∩ T) = 0 := by
  let marginal := Measure.map g μ.variation
  have hfin : IsFiniteMeasure marginal := Measure.isFiniteMeasure_map μ.variation g
  by_contra hne
  obtain ⟨K, hKS, hK, hClose⟩ :=
    hS.exists_isCompact_sdiff_lt (μ := marginal) (measure_ne_top _ _)
      (show ‖μ ((g ⁻¹' S) ∩ T)‖ₑ ≠ 0 from enorm_ne_zero.mpr hne)
  have hsub : (g ⁻¹' K) ∩ T ⊆ (g ⁻¹' S) ∩ T :=
    Set.inter_subset_inter_left _ (Set.preimage_mono hKS)
  have hKmeas : MeasurableSet ((g ⁻¹' K) ∩ T) := (hg hK.measurableSet).inter hT
  have hSmeas : MeasurableSet ((g ⁻¹' S) ∩ T) := (hg hS).inter hT
  have hd : ((g ⁻¹' S) ∩ T) \ ((g ⁻¹' K) ∩ T) = (g ⁻¹' (S \ K)) ∩ T := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  have hDiff : μ ((g ⁻¹' (S \ K)) ∩ T) = μ ((g ⁻¹' S) ∩ T) := by
    rw [← hd, VectorMeasure.of_sdiff hKmeas hSmeas hsub, h0 K hKS hK, sub_zero]
  apply (not_lt_of_ge ((μ.enorm_measure_le_variation _).trans
    (measure_mono Set.inter_subset_left))) 
  rw [← hDiff] at hClose
  simpa only [marginal, Measure.map_apply hg (hS.diff hK.measurableSet)] using hClose

theorem mo389436_extend_rect_null {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    [ProperSpace E] [ProperSpace F] (ν : Measure E)
    (μ : VectorMeasure (E × F) ℝ) [IsFiniteMeasure μ.variation]
    (hC : ∀ {K : Set E} {L : Set F}, IsCompact K → ν K = 0 →
      IsCompact L → μ (K ×ˢ L) = 0) :
    ∀ {A : Set E} {B : Set F}, MeasurableSet A → ν A = 0 → MeasurableSet B →
      μ (A ×ˢ B) = 0 := by
  intro A B hA hAN hB
  have expanded (K : Set E) (hK : IsCompact K) (hKN : ν K = 0) :
      μ (K ×ˢ B) = 0 := by
    have heq (L : Set F) : (Prod.snd ⁻¹' L) ∩ (Prod.fst ⁻¹' K) = K ×ˢ L := by
      ext x
      simp [Set.mem_prod, and_comm]
    rw [← heq]
    apply mo389436_extend_image_null μ Prod.snd measurable_snd (measurable_fst hK.measurableSet) hB
    intro L hLB hL
    rw [heq]
    exact hC hK hKN hL
  have heq (K : Set E) : (Prod.fst ⁻¹' K) ∩ (Prod.snd ⁻¹' B) = K ×ˢ B := by
    ext x
    rfl
  rw [← heq]
  apply mo389436_extend_image_null μ Prod.fst measurable_fst (measurable_snd hB) hA
  intro K hKA hK
  rw [heq]
  exact expanded K hK (measure_mono_null hKA hAN)

theorem mo389436_transverse_ac {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) (μ : VectorMeasure (E × F) ℝ)
    (hR : ∀ {A : Set E} {B : Set F}, MeasurableSet A → ν A = 0 → MeasurableSet B →
      μ (A ×ˢ B) = 0) :
    Measure.map Prod.fst μ.variation ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro A hA hAN
  rw [Measure.map_apply measurable_fst hA]
  let T : Set (E × F) := Prod.fst ⁻¹' A
  have hT : MeasurableSet T := measurable_fst hA
  have hRestrict : μ.restrict T = 0 := by
    apply VectorMeasure.ext_of_generateFrom {S | ∃ B C, MeasurableSet B ∧
      MeasurableSet C ∧ S = B ×ˢ C}
    · rintro S ⟨B, C, hB, hC, rfl⟩
      rw [VectorMeasure.restrict_apply _ hT (hB.prod hC), VectorMeasure.zero_apply]
      have heq : (B ×ˢ C) ∩ T = (B ∩ A) ×ˢ C := by
        ext x
        simp [T, Set.mem_prod, and_assoc, and_left_comm, and_comm]
      rw [heq]
      exact hR (hB.inter hA) (measure_mono_null Set.inter_subset_right hAN) hC
    · convert (generateFrom_prod (α := E) (β := F)).symm using 2
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_image2]
      aesop
    · intro s hs t ht _
      obtain ⟨B, C, hB, hC, rfl⟩ := hs
      obtain ⟨D, G, hD, hG, rfl⟩ := ht
      refine ⟨B ∩ D, C ∩ G, hB.inter hD, hC.inter hG, ?_⟩
      ext x
      simp [Set.mem_prod, and_assoc, and_left_comm, and_comm]
    · rw [VectorMeasure.restrict_apply _ hT MeasurableSet.univ, VectorMeasure.zero_apply,
        Set.univ_inter]
      have heq : T = A ×ˢ (Set.univ : Set F) := by ext x; simp [T]
      rw [heq]
      exact hR hA hAN MeasurableSet.univ
  apply (VectorMeasure.variation_apply_eq_zero hT).mpr
  intro S hST hS
  have h := DFunLike.congr_fun hRestrict S
  simpa only [VectorMeasure.restrict_apply _ hT hS, Set.inter_eq_left.mpr hST,
    VectorMeasure.zero_apply] using h


theorem mo389436_compact_stieltjes_level (μ : SignedMeasure ℝ)
    {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (hval : ∀ t ∈ K, μ (Set.Iic t) = p)
    (hatom : ∀ t ∈ K, μ {t} = 0) : μ K = 0 := by
  classical
  by_cases hne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, VectorMeasure.empty]
  let a := sInf K
  let b := sSup K
  have ha : a ∈ K := hK.sInf_mem hne
  have hb : b ∈ K := hK.sSup_mem hne
  have hKsub : K ⊆ Set.Icc a b :=
    fun t ht => ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩
  have hIoc {c d : ℝ} (hc : c ∈ K) (hd : d ∈ K) (hcd : c ≤ d) :
      μ (Set.Ioc c d) = 0 := by
    have heq : Set.Iic d \ Set.Iic c = Set.Ioc c d := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
    rw [← heq, VectorMeasure.of_sdiff measurableSet_Iic measurableSet_Iic
      (Set.Iic_subset_Iic.mpr hcd), hval d hd, hval c hc, sub_self]
  have hIcc : μ (Set.Icc a b) = 0 := by
    have heq : Set.Icc a b \ {a} = Set.Ioc a b := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
        fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne.symm⟩⟩
    have h := VectorMeasure.of_sdiff (v := μ) (measurableSet_singleton a) measurableSet_Icc
      (Set.singleton_subset_iff.mpr (hKsub ha))
    rw [heq, hIoc ha hb (hKsub ha).2, hatom a ha, sub_zero] at h
    exact h.symm
  let G := {q : ℝ × ℝ // q.1 ∈ K ∧ q.2 ∈ K ∧ q.1 < q.2 ∧
    Disjoint (Set.Ioo q.1 q.2) K}
  let gap (q : G) : Set ℝ := Set.Ioo q.val.1 q.val.2
  have huniq (q q' : G) {t : ℝ} (ht : t ∈ gap q) (ht' : t ∈ gap q') : q = q' := by
    have hbound {c d : ℝ} {w : G} (hc : c ∈ K) (hd : d ∈ K)
        (hct : c < t) (htd : t < d) (hw : t ∈ gap w) :
        c ≤ w.val.1 ∧ w.val.2 ≤ d := by
      constructor
      · by_contra! h
        exact Set.disjoint_left.mp w.property.2.2.2
          ⟨h, hct.trans hw.2⟩ hc
      · by_contra! h
        exact Set.disjoint_left.mp w.property.2.2.2
          ⟨hw.1.trans htd, h⟩ hd
    have h₁ := hbound q.property.1 q.property.2.1 ht.1 ht.2 ht'
    have h₂ := hbound q'.property.1 q'.property.2.1 ht'.1 ht'.2 ht
    exact Subtype.ext (Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2))
  have hdis : Pairwise (fun i j => Disjoint (gap i) (gap j)) := by
    intro q q' hqq
    exact Set.disjoint_left.mpr fun t ht ht' => hqq (huniq q q' ht ht')
  have hex (q : G) : ∃ r : ℚ, (r : ℝ) ∈ gap q := exists_rat_btwn q.property.2.2.1
  choose r hr using hex
  have : Countable G := Function.Injective.countable (f := r) (by
    intro q q' h
    apply huniq q q' (hr q)
    rw [h]
    exact hr q')
  have hjoin : (⋃ q : G, gap q) = Set.Icc a b \ K := by
    ext t
    constructor
    · intro ht
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ht
      exact ⟨⟨(hKsub q.property.1).1.trans hq.1.le,
        hq.2.le.trans (hKsub q.property.2.1).2⟩,
        fun htK => Set.disjoint_left.mp q.property.2.2.2 hq htK⟩
    · rintro ⟨⟨hat, htb⟩, htK⟩
      let L := K ∩ Set.Iic t
      let R := K ∩ Set.Ici t
      have hL : IsCompact L := hK.inter_right isClosed_Iic
      have hR : IsCompact R := hK.inter_right isClosed_Ici
      let c := sSup L
      let d := sInf R
      have hc : c ∈ L := hL.sSup_mem ⟨a, ha, hat⟩
      have hd : d ∈ R := hR.sInf_mem ⟨b, hb, htb⟩
      have hct : c < t := lt_of_le_of_ne hc.2 (fun h => htK (h ▸ hc.1))
      have htd : t < d := lt_of_le_of_ne hd.2 (fun h => htK (h.symm ▸ hd.1))
      have hgap : Disjoint (Set.Ioo c d) K := by
        apply Set.disjoint_left.mpr
        intro z hz hzK
        rcases le_total z t with h | h
        · exact (not_le_of_gt hz.1) (le_csSup hL.bddAbove ⟨hzK, h⟩)
        · exact (not_le_of_gt hz.2) (csInf_le hR.bddBelow ⟨hzK, h⟩)
      exact Set.mem_iUnion.mpr ⟨⟨(c, d), hc.1, hd.1, hct.trans htd, hgap⟩, hct, htd⟩
  have hgap0 (q : G) : μ (gap q) = 0 := by
    have heq : Set.Ioc q.val.1 q.val.2 \ {q.val.2} = gap q := by
      ext t
      simp only [gap, Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩⟩
    rw [← heq, VectorMeasure.of_sdiff (measurableSet_singleton _) measurableSet_Ioc
      (Set.singleton_subset_iff.mpr ⟨q.property.2.2.1, le_rfl⟩),
      hIoc q.property.1 q.property.2.1 q.property.2.2.1.le, hatom _ q.property.2.1, sub_zero]
  have hDiff0 : μ (Set.Icc a b \ K) = 0 := by
    rw [← hjoin, VectorMeasure.of_disjoint_iUnion (fun _ => measurableSet_Ioo) hdis]
    change (∑' (q : G), μ (gap q)) = 0
    simp only [hgap0, tsum_zero]
  rw [VectorMeasure.of_sdiff hK.measurableSet measurableSet_Icc hKsub, hIcc, zero_sub,
    neg_eq_zero] at hDiff0
  exact hDiff0


theorem mo389436_stieltjes_level {μ : SignedMeasure ℝ} [IsFiniteMeasure μ.variation]
    {S : Set ℝ} (hS : MeasurableSet S) (p : ℝ)
    (hval : ∀ t ∈ S, μ (Set.Iic t) = p)
    (hatom : ∀ t ∈ S, μ {t} = 0) : μ.variation S = 0 := by
  apply (VectorMeasure.variation_apply_eq_zero hS).mpr
  intro T hTS hT
  simpa only [Set.preimage_id_eq, Set.inter_univ, id_eq] using
    mo389436_extend_image_null μ id measurable_id MeasurableSet.univ hT
      (fun K hKT hK => by
        simpa only [Set.preimage_id_eq, Set.inter_univ, id_eq] using
          mo389436_compact_stieltjes_level μ hK p
            (fun t ht => hval t (hTS (hKT ht))) (fun t ht => hatom t (hTS (hKT ht))))

theorem mo389436_tail_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ENat) ψ)
    (hs : HasCompactSupport ψ) (s : ℝ) :
    (∫ t in Set.Ioi s, deriv ψ t) = -ψ s := by
  have hc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hc' : HasCompactSupport (deriv ψ) := hs.deriv
  obtain ⟨B, hB⟩ := (hs.isCompact.union hc'.isCompact).bddAbove
  let b := max (B + 1) s
  have hsb : s ≤ b := le_max_right _ _
  have hBb : B < b := (by linarith : B < B + 1).trans_le (le_max_left _ _)
  have h0ψ : ψ b = 0 := by
    by_contra hb
    exact hBb.not_ge (hB (Set.mem_union_left _ (subset_tsupport _ hb)))
  have ht0 {t : ℝ} (ht : b < t) : deriv ψ t = 0 := by
    by_contra hnt
    exact ((hBb.trans ht).not_ge (hB (Set.mem_union_right _ (subset_tsupport _ hnt))))
  have hEq : (∫ t in Set.Ioi s, deriv ψ t) = ∫ t in s..b, deriv ψ t := by
    rw [intervalIntegral.integral_of_le hsb, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      by_cases hst : s < t
      · by_cases htb : t ≤ b
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioi s from hst), Set.indicator_of_mem (show t ∈ Set.Ioc s b from ⟨hst, htb⟩)]
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioi s from hst), Set.indicator_of_notMem
            (show t ∉ Set.Ioc s b from fun h => htb h.2), ht0 (lt_of_not_ge htb)]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi s from hst), Set.indicator_of_notMem
          (show t ∉ Set.Ioc s b from fun h => hst h.1)]
  rw [hEq, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hψ.differentiable (by simp) t) (hc.intervalIntegrable s b), h0ψ, zero_sub]

theorem mo389436_stieltjes_ibp (μ : Measure ℝ) [IsFiniteMeasure μ] {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ENat) ψ) (hs : HasCompactSupport ψ) :
    (∫ t, μ.real (Set.Iio t) * deriv ψ t) = -(∫ t, ψ t ∂μ) := by
  have hψ' : Integrable (deriv ψ) volume :=
    (hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hs.deriv
  let S : Set (ℝ × ℝ) := {w | w.2 < w.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let f : ℝ × ℝ → ℝ := S.indicator (fun w => deriv ψ w.1)
  have hdom : Integrable (fun w : ℝ × ℝ => deriv ψ w.1) (volume.prod μ) := by
    exact hψ'.comp_fst μ
  have hf : Integrable f (volume.prod μ) := hdom.indicator hS
  have hl (t : ℝ) : ∫ s, f (t,s) ∂μ = μ.real (Set.Iio t) * deriv ψ t := by
    have heq : (fun s => f (t,s)) = (Set.Iio t).indicator (fun _ => deriv ψ t) := by
      funext s
      by_cases h : s < t <;> simp [f, S, h]
    rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
  have hr (s : ℝ) : ∫ t, f (t,s) = -ψ s := by
    have heq : (fun t => f (t,s)) = (Set.Ioi s).indicator (deriv ψ) := by
      funext t
      by_cases h : s < t <;> simp [f, S, h]
    rw [heq, integral_indicator measurableSet_Ioi, mo389436_tail_deriv hψ hs]
  simp_rw [← hl]
  rw [← integral_prod _ hf, ← integral_prod_swap f]
  change (∫ z, (f ∘ Prod.swap) z ∂μ.prod volume) = _
  rw [integral_prod _ hf.swap]
  change (∫ s, ∫ t, f (t,s) ∂volume ∂μ) = _
  simp_rw [hr, integral_neg]


theorem mo389436_kernel_disintegrate {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (ρ : Measure (E × ℝ)) [IsFiniteMeasure ρ]
    (hρ : ρ.fst ≪ ν) :
    ∃ κ : ProbabilityTheory.Kernel E ℝ, ∃ _ : ProbabilityTheory.IsSFiniteKernel κ,
      (∀ y, IsFiniteMeasure (κ y)) ∧ ν.compProd κ = ρ := by
  let c : E → ℝ≥0∞ := fun y => ↑((ρ.fst.rnDeriv ν y).toNNReal)
  have hc : Measurable c := (ρ.fst.measurable_rnDeriv ν).ennreal_toNNReal.coe_nnreal_ennreal
  have hc_eq : c =ᵐ[ν] ρ.fst.rnDeriv ν := by
    filter_upwards [ρ.fst.rnDeriv_ne_top ν] with y hy
    exact ENNReal.coe_toNNReal hy
  let κ := ρ.condKernel.withDensity (fun y (_ : ℝ) => c y)
  have hcm : Measurable (Function.uncurry (fun y (_ : ℝ) => c y)) := hc.comp measurable_fst
  have hbase : ν.withDensity c = ρ.fst :=
    (withDensity_congr_ae hc_eq).trans (ρ.fst.withDensity_rnDeriv_eq ν hρ)
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro y
    apply IsFiniteMeasure.mk
    rw [show κ y Set.univ = ∫⁻ _ : ℝ in Set.univ, c y ∂ρ.condKernel y from
      ρ.condKernel.withDensity_apply' hcm y _, Measure.restrict_univ, lintegral_const,
      IsProbabilityMeasure.measure_univ, mul_one]
    exact ENNReal.coe_lt_top
  · rw [← ρ.disintegrate ρ.condKernel, ← hbase]
    ext S hS
    rw [Measure.compProd_apply hS, Measure.compProd_apply hS,
      lintegral_withDensity_eq_lintegral_mul ν hc
        (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS)]
    apply lintegral_congr
    intro y
    rw [show κ y (Prod.mk y ⁻¹' S) =
      ∫⁻ _ : ℝ in Prod.mk y ⁻¹' S, c y ∂ρ.condKernel y from
      ρ.condKernel.withDensity_apply' hcm y _, lintegral_const, Measure.restrict_apply_univ]
    rfl

theorem mo389436_measurable_cdf {E : Type*} [MeasurableSpace E]
    (κ : ProbabilityTheory.Kernel E ℝ) [ProbabilityTheory.IsSFiniteKernel κ] :
    Measurable (fun x : E × ℝ => (κ x.1).real (Set.Iio x.2)) := by
  let η : ProbabilityTheory.Kernel (E × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  let A : Set ((E × ℝ) × ℝ) := {w | w.2 < w.1.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd
    (measurable_snd.comp measurable_fst)
  exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := η) hA).ennreal_toReal

theorem mo389436_signed_variation {E : Type*} [MeasurableSpace E] (μ : SignedMeasure E) :
    μ.variation = μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart := by
  rw [← μ.totalVariation_eq_variation]
  rfl

theorem mo389436_signed_integral {E : Type*} [MeasurableSpace E] (μ : SignedMeasure E)
    {f : E → ℝ} (hp : Integrable f μ.toJordanDecomposition.posPart)
    (hm : Integrable f μ.toJordanDecomposition.negPart) :
    μ.integral f (ContinuousLinearMap.lsmul ℝ ℝ) =
      (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
        (∫ x, f x ∂μ.toJordanDecomposition.negPart) := by
  have hp' : μ.toJordanDecomposition.posPart.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hp
  have hm' : μ.toJordanDecomposition.negPart.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hm
  conv_lhs =>
    rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    ext x y
    simp [smul_eq_mul, mul_comm]
  rw [VectorMeasure.integral_sub_vectorMeasure hp' hm', ← hflip,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

theorem mo389436_integrable_on_prod_test {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {u : E × ℝ → ℝ} (hu : Integrable u (ν.prod volume))
    {g : ℝ → ℝ} (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun x => u x * g x.2) (ν.prod volume) := by
  obtain ⟨C, hC⟩ := hcg.exists_bound_of_continuous hg
  simpa only [mul_comm] using hu.bdd_mul
    (f := fun x => g x.2) (hg.measurable.comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun x => hC x.2)

theorem mo389436_product_weak_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [SigmaFinite ν]
    {u : E × ℝ → ℝ} (hu : Integrable u (ν.prod volume))
    (μ : SignedMeasure (E × ℝ)) [IsFiniteMeasure μ.variation]
    (hWeak : ∀ (φ : E → ℝ) (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ENat) φ →
      HasCompactSupport φ → ContDiff ℝ (⊤ : ENat) ψ → HasCompactSupport ψ →
      μ.integral (fun x => φ x.1 * ψ x.2) (ContinuousLinearMap.lsmul ℝ ℝ) =
        -(∫ x, φ x.1 * (u x * deriv ψ x.2) ∂ν.prod volume)) :
    μ.variation.fst ≪ ν := by
  apply mo389436_transverse_ac ν μ
  apply mo389436_extend_rect_null ν μ
  refine fun {_ _} hK hν hL => mo389436_compact_rect_null ν μ ?_ hK hν hL
  intro ψ hψ hψc
  have huψ := mo389436_integrable_on_prod_test hu (hψ.continuous_deriv (by simp)) hψc.deriv
  refine ⟨fun y => -(∫ t, u (y,t) * deriv ψ t), huψ.integral_prod_left.neg, ?_⟩
  intro φ hφ hφc
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hInt : Integrable (fun x => φ x.1 * (u x * deriv ψ x.2)) (ν.prod volume) :=
    huψ.bdd_mul (hφ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun x => hC x.1)
  rw [hWeak φ ψ hφ hφc hψ hψc, integral_prod _ hInt, ← integral_neg]
  simp_rw [integral_const_mul, mul_neg]


theorem mo389436_local_mul_compact {v g : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun t => v t * g t) volume := by
  let K := tsupport g
  have hK : IsCompact K := hs.isCompact
  have hI := (hv.integrableOn_isCompact hK).mul_continuousOn_of_subset
    hg.continuousOn hK.measurableSet hK (Set.Subset.rfl : K ⊆ K)
  have heq : K.indicator (fun t => v t * g t) = fun t => v t * g t := by
    funext t
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht]
    · have h0 : g t = 0 := by
        by_contra h0
        exact ht (subset_tsupport _ h0)
      rw [Set.indicator_of_notMem ht, h0, mul_zero]
  rw [← heq]
  exact hI.integrable_indicator hK.measurableSet

theorem mo389436_zero_mean_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ENat) f)
    (hs : HasCompactSupport f) (h0 : ∫ t, f t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ENat) ψ ∧ HasCompactSupport ψ ∧ deriv ψ = f := by
  obtain ⟨A, hA⟩ := hs.isCompact.bddBelow
  obtain ⟨B, hB⟩ := hs.isCompact.bddAbove
  let a := A - 1
  let b := max a B
  let ψ := fun t => ∫ s in a..t, f s
  have ha (t : ℝ) (ht : t ≤ a) : f t = 0 := by
    by_contra ht0
    have := hA (subset_tsupport _ ht0)
    dsimp [a] at ht
    linarith
  have hb (t : ℝ) (ht : b < t) : f t = 0 := by
    by_contra ht0
    exact (not_lt_of_ge ((hB (subset_tsupport _ ht0)).trans (le_max_right _ _))) ht
  have hψder (t : ℝ) : HasDerivAt ψ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have heq : deriv ψ = f := funext fun t => (hψder t).deriv
  refine ⟨ψ, ?_, ?_, heq⟩
  · rw [contDiff_iff_forall_nat_le]
    intro n _
    cases n with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hψder x).continuousAt)
    | succ n =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, heq]
      exact ⟨fun x => (hψder x).differentiableAt, by simp, (contDiff_iff_forall_nat_le.mp hf) n le_top⟩
  · apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    intro t ht
    by_cases hta : t ≤ a
    · rw [show ψ t = ∫ s in a..t, f s from rfl, intervalIntegral.integral_symm t a,
        intervalIntegral.integral_of_le hta, ← integral_indicator measurableSet_Ioc]
      have h : (Set.Ioc t a).indicator f = 0 := by
        funext s
        by_cases hmem : s ∈ Set.Ioc t a
        · rw [Set.indicator_of_mem hmem, ha s hmem.2]
          rfl
        · rw [Set.indicator_of_notMem hmem]
          rfl
      rw [h]
      simp
    · have hat : a < t := lt_of_not_ge hta
      have hbt : b < t := lt_of_not_ge (fun h => ht ⟨hat.le, h⟩)
      rw [show ψ t = ∫ s in a..t, f s from rfl, intervalIntegral.integral_of_le hat.le,
        ← integral_indicator measurableSet_Ioc]
      have h : (Set.Ioc a t).indicator f = f := by
        funext s
        by_cases hmem : s ∈ Set.Ioc a t
        · exact Set.indicator_of_mem hmem _
        · rw [Set.indicator_of_notMem hmem]
          by_cases hsa : s ≤ a
          · exact (ha s hsa).symm
          · exact (hb s (hbt.trans (lt_of_not_ge (fun hs => hmem ⟨lt_of_not_ge hsa, hs⟩)))).symm
      rw [h, h0]

theorem mo389436_ae_weak_line_constant {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {v : E → ℝ → ℝ}
    (hv : ∀ᵐ y ∂ν, LocallyIntegrable (v y) volume)
    (hWeak : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ENat) ψ → HasCompactSupport ψ →
        ∀ᵐ y ∂ν, ∫ t, v y t * deriv ψ t = 0) :
    ∀ᵐ y ∂ν, ∃ c : ℝ, ∀ᵐ t ∂volume, v y t = c := by
  classical
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let η := bump.normed volume
  have hη : ContDiff ℝ (⊤ : ENat) η := bump.contDiff_normed
  have hηc : HasCompactSupport η := bump.hasCompactSupport_normed
  have hη1 : ∫ t, η t = 1 := bump.integral_normed
  let K (q : ℚ × ℚ) : Set ℝ := Set.Icc (q.1 : ℝ) (q.2 : ℝ)
  have ex (q : ℚ × ℚ) := mo389436_smooth_indicator (K q) isCompact_Icc
  choose g C hC hgC hg hgCpt hg01 hgLimit using ex
  have hAE : ∀ᵐ y ∂ν, ∀ (q : ℚ × ℚ) (k : ℕ),
      (∫ t, v y t * g q k t) = (∫ t, g q k t) * (∫ t, v y t * η t) := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro k
    let m := ∫ t, g q k t
    let f := fun t => g q k t - m * η t
    have hgInt := (hg q k).continuous.integrable_of_hasCompactSupport (μ := volume) (hgCpt q k)
    have hηInt := hη.continuous.integrable_of_hasCompactSupport (μ := volume) hηc
    have hf : ContDiff ℝ (⊤ : ENat) f := (hg q k).sub (contDiff_const.mul hη)
    have hfc : HasCompactSupport f := (hgCpt q k).sub (hηc.comp_left (mul_zero m))
    have hf0 : ∫ t, f t = 0 := by
      rw [integral_sub hgInt (hηInt.const_mul m), integral_const_mul, hη1, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψc, hder⟩ := mo389436_zero_mean_primitive hf hfc hf0
    filter_upwards [hWeak ψ hψ hψc, hv] with y hy hyInt
    rw [hder] at hy
    change (∫ t, v y t * (g q k t - m * η t)) = 0 at hy
    have i₁ := mo389436_local_mul_compact hyInt (hg q k).continuous (hgCpt q k)
    have i₂ := mo389436_local_mul_compact hyInt hη.continuous hηc
    have hmul (t : ℝ) : v y t * (g q k t - m * η t) =
        v y t * g q k t - m * (v y t * η t) := by ring
    simp_rw [hmul] at hy
    rw [integral_sub i₁ (i₂.const_mul m), integral_const_mul, sub_eq_zero] at hy
    exact hy
  filter_upwards [hv, hAE] with y hy hyEq
  let c := ∫ t, v y t * η t
  refine ⟨c, ?_⟩
  have hKsub (q : ℚ × ℚ) : K q ⊆ C q := by
    intro t ht
    have htend := hgLimit q t
    rw [Set.indicator_of_mem ht] at htend
    by_contra hnot
    have hzero (k : ℕ) : g q k t = 0 :=
      Function.notMem_support.mp (fun h => hnot (hgC q k (subset_tsupport _ h)))
    simp only [hzero] at htend
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)
  have hLim (q : ℚ × ℚ) :
      Tendsto (fun k => ∫ t, v y t * g q k t) atTop (𝓝 (∫ t in K q, v y t)) := by
    rw [← integral_indicator (by exact measurableSet_Icc)]
    refine tendsto_integral_of_dominated_convergence ((C q).indicator fun t => ‖v y t‖)
      (fun k => (mo389436_local_mul_compact hy (hg q k).continuous
        (hgCpt q k)).aestronglyMeasurable) ?_ ?_ ?_
    · have hi : IntegrableOn (fun t => ‖v y t‖) (C q) volume :=
        (hy.integrableOn_isCompact (hC q)).norm
      exact hi.integrable_indicator (hC q).measurableSet
    · intro k
      filter_upwards with t
      by_cases ht : t ∈ C q
      · rw [Set.indicator_of_mem ht, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by
          rw [Real.norm_of_nonneg (hg01 q k t).1]
          exact (hg01 q k t).2)
      · have : g q k t = 0 := Function.notMem_support.mp (fun h => ht (hgC q k (subset_tsupport _ h)))
        rw [this, mul_zero, norm_zero, Set.indicator_of_notMem ht]
    · filter_upwards with t
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => v y t) atTop (𝓝 (v y t))).mul
        (hgLimit q t)
      by_cases ht : t ∈ K q <;> simpa [ht] using h
  have hLim' (q : ℚ × ℚ) :
      Tendsto (fun k => ∫ t, g q k t) atTop (𝓝 ((volume : Measure ℝ).real (K q))) := by
    have hC1 : (∫ t in K q, (1 : ℝ)) = (volume : Measure ℝ).real (K q) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← hC1, ← integral_indicator (show MeasurableSet (K q) from measurableSet_Icc)]
    refine tendsto_integral_of_dominated_convergence ((C q).indicator fun _ => (1 : ℝ))
      (fun k => (hg q k).continuous.aestronglyMeasurable) ?_ ?_
      (Eventually.of_forall (hgLimit q))
    · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (C q) volume :=
        integrableOn_const ((hC q).measure_lt_top (μ := volume)).ne
      exact hi.integrable_indicator (hC q).measurableSet
    · intro k
      filter_upwards with t
      by_cases ht : t ∈ C q
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (hg01 q k t).1]
        exact (hg01 q k t).2
      · have : g q k t = 0 := Function.notMem_support.mp (fun h => ht (hgC q k (subset_tsupport _ h)))
        rw [this, norm_zero, Set.indicator_of_notMem ht]
  have hQ (q : ℚ × ℚ) : (∫ t in K q, v y t) = (volume : Measure ℝ).real (K q) * c :=
    tendsto_nhds_unique ((hLim q).congr (hyEq q)) ((hLim' q).mul_const c)
  let w := fun t => v y t - c
  have hw : LocallyIntegrable w volume := hy.sub (locallyIntegrable_const c)
  have hK0 (q : ℚ × ℚ) : (∫ t in K q, w t) = 0 := by
    have hc : IntegrableOn (fun _ : ℝ => c) (K q) volume :=
      locallyIntegrable_const c |>.integrableOn_isCompact isCompact_Icc
    rw [integral_sub (hy.integrableOn_isCompact (show IsCompact (K q) from isCompact_Icc)) hc,
      hQ, setIntegral_const, smul_eq_mul, sub_self]
  have hInterval (a b : ℝ) : IntervalIntegrable w volume a b := by
    have h := hw.integrableOn_isCompact (isCompact_Icc (a := min a b) (b := max a b))
    refine ⟨h.mono_set ?_, h.mono_set ?_⟩ <;> intro t ht
    · exact ⟨(min_le_left _ _).trans ht.1.le, ht.2.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ht.1.le, ht.2.trans (le_max_left _ _)⟩
  let W := fun x => ∫ t in (0 : ℝ)..x, w t
  have hW : Continuous W := intervalIntegral.continuous_primitive hInterval 0
  have hQ0 (q : ℚ) : W (q : ℝ) = 0 := by
    change (∫ t in (0 : ℝ)..(q : ℝ), w t) = 0
    by_cases hq : (0 : ℝ) ≤ q
    · rw [intervalIntegral.integral_of_le hq, ← integral_Icc_eq_integral_Ioc]
      simpa only [K, Rat.cast_zero] using hK0 (0, q)
    · rw [intervalIntegral.integral_symm (q : ℝ) 0,
        intervalIntegral.integral_of_le (le_of_not_ge hq), ← integral_Icc_eq_integral_Ioc]
      rw [show (∫ t in Set.Icc (q : ℝ) 0, w t) = 0 by
        simpa only [K, Rat.cast_zero] using hK0 (q, 0), neg_zero]
  have heq : W = fun _ => 0 := by
    have hd := (Rat.denseRange_cast (𝕜 := ℝ)).closure_range
    have he : Set.EqOn W (fun _ => 0) (Set.range ((↑) : ℚ → ℝ)) := by
      rintro x ⟨q, rfl⟩
      exact hQ0 q
    exact funext fun x => he.closure hW continuous_const (by rw [hd]; exact Set.mem_univ _)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw] with t ht
  have hwt := (ht 0).deriv
  change deriv W t = w t at hwt
  rw [heq, deriv_const] at hwt
  exact sub_eq_zero.mp hwt.symm


theorem mo389436_kernel_cdf_local {E : Type*} [MeasurableSpace E]
    (κ : ProbabilityTheory.Kernel E ℝ) [ProbabilityTheory.IsSFiniteKernel κ]
    (y : E) [IsFiniteMeasure (κ y)] :
    LocallyIntegrable (fun t => (κ y).real (Set.Iio t)) volume := by
  have hm : Measurable (fun t => (κ y).real (Set.Iio t)) :=
    (mo389436_measurable_cdf κ).comp (measurable_const.prodMk measurable_id)
  rw [locallyIntegrable_iff]
  intro K hK
  have hi : IntegrableOn (fun _ : ℝ => (κ y).real Set.univ) K volume :=
    integrableOn_const (hK.measure_lt_top (μ := volume)).ne
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ (κ y).real (Set.Iio t) from ENNReal.toReal_nonneg)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))

theorem mo389436_kernel_expectation_integrable {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [SigmaFinite ν] (κ : ProbabilityTheory.Kernel E ℝ)
    [ProbabilityTheory.IsSFiniteKernel κ] {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x : E × ℝ => g x.2) (ν.compProd κ)) :
    Integrable (fun y => ∫ t, g t ∂κ y) ν := by
  have h := (Measure.integrable_compProd_iff (hg.comp measurable_snd).aestronglyMeasurable).mp hi
  refine h.2.mono' ?_ (Eventually.of_forall fun y => norm_integral_le_integral_norm _)
  exact (hg.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable

theorem mo389436_cdf_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ] (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, ∀ t ≤ a, ρ.real (Set.Iio t) < ε := by
  let S : ℕ → Set ℝ := fun k => Set.Iio (-(k : ℝ))
  have hs : Antitone S := fun i j hij =>
    Set.Iio_subset_Iio (neg_le_neg (Nat.cast_le.mpr hij))
  have hEmpty : (⋂ k, S k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    push_neg
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact ⟨k, by simpa [S] using (show -(k : ℝ) ≤ x by linarith)⟩
  have h := tendsto_measure_iInter_atTop (μ := ρ)
    (fun k : ℕ => (measurableSet_Iio (a := -(k : ℝ))).nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  rw [hEmpty, measure_empty] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨-(k : ℝ), fun t ht => ?_⟩
  have hlt : ρ (Set.Iio t) < ENNReal.ofReal ε :=
    (measure_mono (Set.Iio_subset_Iio ht)).trans_lt hk
  have hlt' := (ENNReal.toReal_lt_toReal (measure_ne_top ρ (Set.Iio t)) ENNReal.ofReal_ne_top).2 hlt
  simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using hlt'

theorem mo389436_cdf_zero_constant {u : ℝ → ℝ} (hu : Integrable u volume)
    (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (c : ℝ)
    (h : ∀ᵐ t ∂volume, u t - (ρ₁.real (Set.Iio t) - ρ₂.real (Set.Iio t)) = c) : c = 0 := by
  by_contra hc
  have hc' : 0 < |c| := abs_pos.mpr hc
  obtain ⟨a, ha⟩ := mo389436_cdf_tail ρ₁ (|c| / 4) (by linarith)
  obtain ⟨b, hb⟩ := mo389436_cdf_tail ρ₂ (|c| / 4) (by linarith)
  have hle : (volume : Measure ℝ) (Set.Iio (min a b)) ≤
      volume {t | |c| / 2 ≤ ‖u t‖} := by
    apply measure_mono_ae
    filter_upwards [h] with t ht htAB
    have hta : t ≤ a := htAB.le.trans (min_le_left _ _)
    have htb : t ≤ b := htAB.le.trans (min_le_right _ _)
    have hBound : |ρ₁.real (Set.Iio t) - ρ₂.real (Set.Iio t)| ≤ |c| / 2 := by
      apply abs_le.mpr
      have h₁ : 0 ≤ ρ₁.real (Set.Iio t) := ENNReal.toReal_nonneg
      have h₂ : 0 ≤ ρ₂.real (Set.Iio t) := ENNReal.toReal_nonneg
      constructor <;> linarith [ha t hta, hb t htb]
    have htri := abs_sub (u t) (ρ₁.real (Set.Iio t) - ρ₂.real (Set.Iio t))
    rw [ht] at htri
    change |c| / 2 ≤ |u t|
    linarith
  rw [Real.volume_Iio] at hle
  exact (not_lt_of_ge hle) (hu.measure_norm_ge_lt_top (by linarith))

theorem mo389436_product_weak_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [SigmaFinite ν]
    {u : E × ℝ → ℝ} (hu : Integrable u (ν.prod volume))
    (μ : SignedMeasure (E × ℝ))
    (κ₁ κ₂ : ProbabilityTheory.Kernel E ℝ)
    [ProbabilityTheory.IsSFiniteKernel κ₁] [ProbabilityTheory.IsSFiniteKernel κ₂]
    (hk₁ : ∀ y, IsFiniteMeasure (κ₁ y)) (hk₂ : ∀ y, IsFiniteMeasure (κ₂ y))
    (h₁ : ν.compProd κ₁ = μ.toJordanDecomposition.posPart)
    (h₂ : ν.compProd κ₂ = μ.toJordanDecomposition.negPart)
    (hWeak : ∀ (φ : E → ℝ) (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ENat) φ →
      HasCompactSupport φ → ContDiff ℝ (⊤ : ENat) ψ → HasCompactSupport ψ →
      μ.integral (fun x => φ x.1 * ψ x.2) (ContinuousLinearMap.lsmul ℝ ℝ) =
        -(∫ x, φ x.1 * (u x * deriv ψ x.2) ∂ν.prod volume)) :
    ∀ᵐ y ∂ν, ∀ᵐ t ∂volume,
      u (y,t) = (κ₁ y).real (Set.Iio t) - (κ₂ y).real (Set.Iio t) := by
  let v : E → ℝ → ℝ := fun y t => u (y,t) -
    ((κ₁ y).real (Set.Iio t) - (κ₂ y).real (Set.Iio t))
  have hv : ∀ᵐ y ∂ν, LocallyIntegrable (v y) volume := by
    filter_upwards [hu.prod_right_ae] with y hy
    let _ := hk₁ y
    let _ := hk₂ y
    exact hy.locallyIntegrable.sub
      ((mo389436_kernel_cdf_local κ₁ y).sub (mo389436_kernel_cdf_local κ₂ y))
  have hDiff (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ENat) ψ) (hcψ : HasCompactSupport ψ) :
      ∀ᵐ y ∂ν, (∫ t, v y t * deriv ψ t) = 0 := by
    have huψ := mo389436_integrable_on_prod_test hu (hψ.continuous_deriv (by simp)) hcψ.deriv
    have hb (τ : Measure (E × ℝ)) [IsFiniteMeasure τ] :
        Integrable (fun x => ψ x.2) τ := by
      obtain ⟨C, hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
      exact (integrable_const C).mono' (hψ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun x => hC x.2)
    let wU := fun y => ∫ t, u (y,t) * deriv ψ t
    let w₁ := fun y => ∫ t, ψ t ∂κ₁ y
    let w₂ := fun y => ∫ t, ψ t ∂κ₂ y
    have hwU : Integrable wU ν := huψ.integral_prod_left
    have hw₁ : Integrable w₁ ν :=
      mo389436_kernel_expectation_integrable κ₁ hψ.continuous.measurable (h₁ ▸ hb _)
    have hw₂ : Integrable w₂ ν :=
      mo389436_kernel_expectation_integrable κ₂ hψ.continuous.measurable (h₂ ▸ hb _)
    have heq : ∀ᵐ y ∂ν, wU y + w₁ y - w₂ y = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hwU.add hw₁).sub hw₂).locallyIntegrable
      intro φ hφ hcφ
      obtain ⟨C, hC⟩ := hcφ.exists_bound_of_continuous hφ.continuous
      let g : E × ℝ → ℝ := fun x => φ x.1 * ψ x.2
      have hbound {τ : Measure (E × ℝ)} (h : Integrable (fun x => ψ x.2) τ) : Integrable g τ :=
        h.bdd_mul (f := fun x : E × ℝ => φ x.1) (g := fun x => ψ x.2)
          (hφ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun x => hC x.1)
      have hInt : Integrable (fun x => φ x.1 * (u x * deriv ψ x.2)) (ν.prod volume) :=
        huψ.bdd_mul (hφ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun x => hC x.1)
      have hgp : Integrable g μ.toJordanDecomposition.posPart := hbound (hb _)
      have hgm : Integrable g μ.toJordanDecomposition.negPart := hbound (hb _)
      have hKernel₁ : (∫ x, g x ∂μ.toJordanDecomposition.posPart) = ∫ y, φ y * w₁ y ∂ν := by
        rw [← h₁, Measure.integral_compProd (h₁ ▸ hgp)]
        exact integral_congr_ae (Eventually.of_forall fun y => integral_const_mul (φ y) _)
      have hKernel₂ : (∫ x, g x ∂μ.toJordanDecomposition.negPart) = ∫ y, φ y * w₂ y ∂ν := by
        rw [← h₂, Measure.integral_compProd (h₂ ▸ hgm)]
        exact integral_congr_ae (Eventually.of_forall fun y => integral_const_mul (φ y) _)
      have hProd : (∫ x, φ x.1 * (u x * deriv ψ x.2) ∂ν.prod volume) = ∫ y, φ y * wU y ∂ν := by
        rw [integral_prod _ hInt]
        exact integral_congr_ae (Eventually.of_forall fun y => integral_const_mul (φ y) _)
      have hh := hWeak φ ψ hφ hcφ hψ hcψ
      change μ.integral g _ = _ at hh
      rw [mo389436_signed_integral μ hgp hgm, hKernel₁, hKernel₂, hProd] at hh
      have hI {w : E → ℝ} (hw : Integrable w ν) : Integrable (fun y => φ y * w y) ν :=
        hw.bdd_mul hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
      simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add]
      have hsub := integral_sub ((hI hwU).add (hI hw₁)) (hI hw₂)
      have hadd := integral_add (hI hwU) (hI hw₁)
      simp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
      rw [hsub, hadd]
      linarith
    filter_upwards [heq, huψ.prod_right_ae] with y hy hInt
    let _ := hk₁ y
    let _ := hk₂ y
    have hi₁ := mo389436_local_mul_compact (mo389436_kernel_cdf_local κ₁ y)
      (hψ.continuous_deriv (by simp)) hcψ.deriv
    have hi₂ := mo389436_local_mul_compact (mo389436_kernel_cdf_local κ₂ y)
      (hψ.continuous_deriv (by simp)) hcψ.deriv
    simp only [v, sub_mul]
    have hsub := integral_sub hInt (hi₁.sub hi₂)
    have hsub' := integral_sub hi₁ hi₂
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hsub', mo389436_stieltjes_ibp _ hψ hcψ, mo389436_stieltjes_ibp _ hψ hcψ]
    change wU y + w₁ y - w₂ y = 0 at hy
    linarith
  filter_upwards [mo389436_ae_weak_line_constant hv hDiff, hu.prod_right_ae]
    with y ⟨c, hc⟩ hy
  let _ := hk₁ y
  let _ := hk₂ y
  have h0 := mo389436_cdf_zero_constant hy (κ₁ y) (κ₂ y) c hc
  rw [h0] at hc
  filter_upwards [hc] with t ht
  exact sub_eq_zero.mp ht


theorem mo389436_ae_closedBall_density_compl {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] [IsUnifLocDoublingMeasure ν]
    {S : Set E} (hS : MeasurableSet S) :
    ∀ᵐ y ∂ν, y ∈ S →
      Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩ Sᶜ) / ν (Metric.closedBall y r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let V := IsUnifLocDoublingMeasure.vitaliFamily ν 1
  filter_upwards [V.ae_tendsto_measure_inter_div_of_measurableSet hS.compl] with y hy hSy
  have hB : Tendsto (fun r : ℝ => Metric.closedBall y r) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (V.filterAt y) := by
    refine IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt ν
      (K := 1) (fun _ : ℝ => y) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [id_eq, one_mul, Metric.mem_closedBall, dist_self]
    exact (show 0 < r from hr).le
  have hn : y ∉ Sᶜ := fun h => h hSy
  simpa only [Function.comp_def, Set.indicator_of_notMem hn, Set.inter_comm] using hy.comp hB

def mo389436_CylinderLimit {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ν : Measure E) (u : E × ℝ → ℝ) (x : E × ℝ) (s : Set (E × ℝ)) (a : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun r : ℝ =>
    (ν.prod volume) (((Metric.closedBall x.1 r ×ˢ Metric.closedBall x.2 r) ∩ s) ∩
      {z | ε ≤ |u z - a|}) /
        (ν (Metric.closedBall x.1 r) * volume (Metric.closedBall x.2 r)))
    (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)

theorem mo389436_continuous_slice_cylinder {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (ν : Measure E)
    [IsLocallyFiniteMeasure ν] [IsUnifLocDoublingMeasure ν] {u : E × ℝ → ℝ}
    (hu : Measurable u) : ∀ᵐ y ∂ν, ∀ t a : ℝ,
      (∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t δ),
        |u (y,s) - a| < ε) →
      mo389436_CylinderLimit ν u (y,t) Set.univ a := by
  let Q := (ℚ × ℚ) × (ℚ × ℚ)
  let Bad (q : Q) : Set (E × ℝ) :=
    {z | z.2 ∈ Set.Icc (q.1.1 : ℝ) (q.1.2 : ℝ) ∧
       u z ∉ Set.Icc (q.2.1 : ℝ) (q.2.2 : ℝ)}
  have hBad (q : Q) : MeasurableSet (Bad q) :=
    (measurable_snd measurableSet_Icc).inter (hu measurableSet_Icc.compl)
  let S (q : Q) : Set E := {z | volume (Prod.mk z ⁻¹' Bad q) = 0}
  have hS (q : Q) : MeasurableSet (S q) := by
    exact (measurable_measure_prodMk_left (ν := volume) (hBad q)) (measurableSet_singleton _)
  have hc : ∀ᵐ y ∂ν, ∀ q : Q, y ∈ S q →
      Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩ (S q)ᶜ) / ν (Metric.closedBall y r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    ae_all_iff.mpr fun q => mo389436_ae_closedBall_density_compl ν (hS q)
  filter_upwards [hc] with y hy t a hs ε hε
  obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (show a - ε < a by linarith)
  obtain ⟨h, hh₁, hh₂⟩ := exists_rat_btwn (show a < a + ε by linarith)
  have he : 0 < min (a - (l : ℝ)) ((h : ℝ) - a) :=
    lt_min (sub_pos.mpr hl₂) (sub_pos.mpr hh₁)
  obtain ⟨δ, hδ, htSlice⟩ := hs _ he
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn (show t - δ < t by linarith)
  obtain ⟨d, hd₁, hd₂⟩ := exists_rat_btwn (show t < t + δ by linarith)
  let q : Q := ((c,d),(l,h))
  have hI : Set.Icc (c : ℝ) (d : ℝ) ⊆ Metric.ball t δ := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hyS : y ∈ S q := by
    have hgood := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp htSlice
    have hAe : ∀ᵐ z ∂volume, z ∉ Prod.mk y ⁻¹' Bad q := by
      filter_upwards [hgood] with z hz hzBad
      change z ∈ Set.Icc (c : ℝ) (d : ℝ) ∧ u (y,z) ∉ Set.Icc (l : ℝ) (h : ℝ) at hzBad
      apply hzBad.2
      have hh := hz (hI hzBad.1)
      have h₁ := (abs_lt.mp (hh.trans_le (min_le_left _ _))).1
      have h₂ := (abs_lt.mp (hh.trans_le (min_le_right _ _))).2
      exact ⟨by linarith, by linarith⟩
    change volume (Prod.mk y ⁻¹' Bad q) = 0
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAe
  have hρ : 0 < min (t - (c : ℝ)) ((d : ℝ) - t) :=
    lt_min (sub_pos.mpr hc₂) (sub_pos.mpr hd₁)
  have hB : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (0 < r ∧ r < min (t - (c : ℝ)) ((d : ℝ) - t)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hρ)] with r h1 h2
    exact ⟨h1,h2⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy q hyS)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hB] with r ⟨hr, hr'⟩
  let B := Metric.closedBall y r
  let C := Metric.closedBall t r
  let H : Set (E × ℝ) := (B ×ˢ C) ∩ {z | ε ≤ |u z - a|}
  have hH : MeasurableSet H := (measurableSet_closedBall.prod measurableSet_closedBall).inter
    (measurableSet_le measurable_const (hu.sub measurable_const).abs)
  have hVertical : C ⊆ Set.Icc (c : ℝ) (d : ℝ) := by
    intro z hz
    have hz' := abs_le.mp ((by simpa only [C, Metric.mem_closedBall, Real.dist_eq] using hz : |z - t| ≤ r))
    constructor <;> linarith [hr'.trans_le (min_le_left _ _), hr'.trans_le (min_le_right _ _)]
  have hCap : (ν.prod volume) (H ∩ (Prod.fst ⁻¹' S q)) = 0 := by
    rw [Measure.prod_apply (hH.inter (measurable_fst (hS q)))]
    have h0 (v : E) : volume (Prod.mk v ⁻¹' (H ∩ Prod.fst ⁻¹' S q)) = 0 := by
      by_cases hv : v ∈ S q
      · apply measure_mono_null _ hv
        intro z hz
        refine ⟨hVertical hz.1.1.2, ?_⟩
        intro hz'
        change u (v,z) ∈ Set.Icc (l : ℝ) (h : ℝ) at hz'
        have hd := hz.1.2
        change ε ≤ |u (v,z) - a| at hd
        exact (not_lt_of_ge hd) (abs_lt.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
      · have : (Prod.mk v ⁻¹' (H ∩ Prod.fst ⁻¹' S q)) = ∅ := by
          exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => hv hz.2
        rw [this, measure_empty]
    simp only [h0, lintegral_zero]
  have hDom : (ν.prod volume) H ≤ ν (B ∩ (S q)ᶜ) * volume C := by
    have heq : H ⊆ (H ∩ (Prod.fst ⁻¹' S q)) ∪ ((B ∩ (S q)ᶜ) ×ˢ C) := by
      intro z hz
      by_cases hzS : z.1 ∈ S q
      · exact Or.inl ⟨hz,hzS⟩
      · exact Or.inr ⟨⟨hz.1.1,hzS⟩,hz.1.2⟩
    exact (measure_mono heq).trans ((measure_union_le _ _).trans_eq (by
      rw [hCap, zero_add, Measure.prod_prod]))
  have hC0 : (volume : Measure ℝ) C ≠ 0 := by
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * r)).ne'
  have hCfin : (volume : Measure ℝ) C ≠ ∞ := by
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  simp only [Prod.fst, Prod.snd, Set.inter_univ]
  exact (ENNReal.div_le_div_right hDom _).trans_eq
    (ENNReal.mul_div_mul_right _ _ hC0 hCfin)


theorem mo389436_punctured_measure (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (t ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ρ (Metric.closedBall t r \ {t}) < ENNReal.ofReal ε := by
  let S : ℕ → Set ℝ := fun k => Metric.closedBall t (mo389436_radius k) \ {t}
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_closedBall.diff (measurableSet_singleton t)
  have hR : Antitone mo389436_radius := by
    intro i j hij
    unfold mo389436_radius
    apply one_div_le_one_div_of_le
    · positivity
    · gcongr
  have hs : Antitone S := fun i j hij =>
    Set.sdiff_subset_sdiff_left (Metric.closedBall_subset_closedBall (hR hij))
  have h0 : (⋂ k, S k) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxAt (k : ℕ) := Set.mem_iInter.mp hx k
    have hxne : x ≠ t := (hxAt 0).2
    have hpos : 0 < dist x t := dist_pos.mpr hxne
    obtain ⟨k, hk⟩ := ((mo389436_radius_tendsto.mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hpos)).exists
    exact (not_lt_of_ge (hxAt k).1) hk
  have ht := tendsto_measure_iInter_atTop (μ := ρ) (fun k => (hS k).nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨mo389436_radius k, mo389436_radius_pos k, hk⟩

theorem mo389436_cdf_traces (μ : SignedMeasure ℝ) [IsFiniteMeasure μ.variation]
    (t ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, (∀ s ∈ Metric.ball t r, s ≤ t → |μ (Set.Iio s) - μ (Set.Iio t)| < ε) ∧
      (∀ s ∈ Metric.ball t r, t < s → |μ (Set.Iio s) - μ (Set.Iic t)| < ε) := by
  obtain ⟨r, hr, hR⟩ := mo389436_punctured_measure μ.variation t ε hε
  refine ⟨r, hr, ?_, ?_⟩
  · intro s hs hst
    have hsub : Set.Iio t \ Set.Iio s ⊆ Metric.closedBall t r \ {t} := by
      intro x hx
      have hs' := abs_lt.mp ((by simpa only [Metric.mem_ball, Real.dist_eq] using hs : |s - t| < r))
      have hxt : x < t := hx.1
      have hsx : s ≤ x := le_of_not_gt hx.2
      exact ⟨(by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith), hxt.ne⟩
    have h := (μ.enorm_measure_le_variation (Set.Iio t \ Set.Iio s)).trans_lt
      ((measure_mono hsub).trans_lt hR)
    rw [VectorMeasure.of_sdiff measurableSet_Iio measurableSet_Iio (Set.Iio_subset_Iio hst)] at h
    have h' := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).2 h
    rw [toReal_enorm, ENNReal.toReal_ofReal hε.le, Real.norm_eq_abs, abs_sub_comm] at h'
    exact h'
  · intro s hs hst
    have hsub : Set.Iio s \ Set.Iic t ⊆ Metric.closedBall t r \ {t} := by
      intro x hx
      have hs' := abs_lt.mp ((by simpa only [Metric.mem_ball, Real.dist_eq] using hs : |s - t| < r))
      have hxs : x < s := hx.1
      have htx : t < x := lt_of_not_ge hx.2
      exact ⟨(by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith), htx.ne'⟩
    have h := (μ.enorm_measure_le_variation (Set.Iio s \ Set.Iic t)).trans_lt
      ((measure_mono hsub).trans_lt hR)
    rw [VectorMeasure.of_sdiff measurableSet_Iic measurableSet_Iio (Set.Iic_subset_Iio.mpr hst)] at h
    have h' := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).2 h
    rw [toReal_enorm, ENNReal.toReal_ofReal hε.le, Real.norm_eq_abs] at h'
    exact h'

theorem mo389436_cdf_atom {μ : SignedMeasure ℝ} (t : ℝ) :
    μ (Set.Iic t) - μ (Set.Iio t) = μ {t} := by
  rw [← VectorMeasure.of_sdiff measurableSet_Iio measurableSet_Iic Set.Iio_subset_Iic_self]
  congr 1
  ext s
  simpa only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff, not_lt] using
    (le_antisymm_iff : s = t ↔ s ≤ t ∧ t ≤ s).symm

theorem mo389436_ae_cdf_continuous_slice {u : ℝ → ℝ} (μ : SignedMeasure ℝ)
    [IsFiniteMeasure μ.variation] (hu : ∀ᵐ s ∂volume, u s = μ (Set.Iio s))
    {t : ℝ} (hatom : μ {t} = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t δ),
      |u s - μ (Set.Iio t)| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hL, hR⟩ := mo389436_cdf_traces μ t ε hε
  refine ⟨δ,hδ, ?_⟩
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hu] with s hs hst
  rw [hs]
  by_cases h : s ≤ t
  · exact hL s hst h
  · have heq : μ (Set.Iic t) = μ (Set.Iio t) := sub_eq_zero.mp ((mo389436_cdf_atom t).trans hatom)
    rw [← heq]
    exact hR s hst (lt_of_not_ge h)


theorem mo389436_sliced_level {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (μ : SignedMeasure (E × ℝ))
    (κ₁ κ₂ : ProbabilityTheory.Kernel E ℝ)
    [ProbabilityTheory.IsSFiniteKernel κ₁] [ProbabilityTheory.IsSFiniteKernel κ₂]
    (hk₁ : ∀ y, IsFiniteMeasure (κ₁ y)) (hk₂ : ∀ y, IsFiniteMeasure (κ₂ y))
    (h₁ : ν.compProd κ₁ = μ.toJordanDecomposition.posPart)
    (h₂ : ν.compProd κ₂ = μ.toJordanDecomposition.negPart)
    {A : Set (E × ℝ)} (hA : MeasurableSet A) (p : ℝ)
    (hGood : ∀ᵐ y ∂ν, ∀ t, (y,t) ∈ A →
      ((κ₁ y).real (Set.Iio t) - (κ₂ y).real (Set.Iio t) = p) ∧
        (κ₁ y).real {t} - (κ₂ y).real {t} = 0) :
    μ.variation A = 0 := by
  apply (VectorMeasure.variation_apply_eq_zero hA).mpr
  intro T hTA hT
  have hSections : (fun y => (κ₁ y) (Prod.mk y ⁻¹' T)) =ᵐ[ν]
      (fun y => (κ₂ y) (Prod.mk y ⁻¹' T)) := by
    filter_upwards [hGood] with y hy
    let _ := hk₁ y
    let _ := hk₂ y
    let σ : SignedMeasure ℝ := (κ₁ y).toSignedMeasure - (κ₂ y).toSignedMeasure
    have hσ (B : Set ℝ) (hB : MeasurableSet B) : σ B = (κ₁ y).real B - (κ₂ y).real B := by
      simp only [σ, VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hB]
    let _ : IsFiniteMeasure σ.variation := by
      apply isFiniteMeasure_of_le (μ := κ₁ y + κ₂ y)
      have := VectorMeasure.variation_add_le (μ := (κ₁ y).toSignedMeasure)
        (ν := -(κ₂ y).toSignedMeasure)
      simpa only [σ, sub_eq_add_neg, VectorMeasure.variation_neg, Measure.variation_toSignedMeasure] using this
    have ht : MeasurableSet (Prod.mk y ⁻¹' T) := measurable_prodMk_left hT
    have hv (t : ℝ) (ht : t ∈ Prod.mk y ⁻¹' T) : σ (Set.Iic t) = p ∧ σ {t} = 0 := by
      have hy' := hy t (hTA ht)
      have ha : σ {t} = 0 := (hσ _ (measurableSet_singleton t)).trans hy'.2
      have hp : σ (Set.Iio t) = p := (hσ _ measurableSet_Iio).trans hy'.1
      exact ⟨by linarith [mo389436_cdf_atom (μ := σ) t], ha⟩
    have h0 := mo389436_stieltjes_level ht p (fun t h => (hv t h).1) (fun t h => (hv t h).2)
    have h0' := (VectorMeasure.variation_apply_eq_zero ht).mp h0 _ Set.Subset.rfl ht
    rw [hσ _ ht, sub_eq_zero] at h0'
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact h0'
  have hPart : μ.toJordanDecomposition.posPart T = μ.toJordanDecomposition.negPart T := by
    rw [← h₁, ← h₂, Measure.compProd_apply hT, Measure.compProd_apply hT]
    exact lintegral_congr_ae hSections
  conv_lhs =>
    rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hT,
    Measure.toSignedMeasure_apply_measurable hT]
  exact sub_eq_zero.mpr (congrArg ENNReal.toReal hPart)

theorem mo389436_sliced_level_outer {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (μ : SignedMeasure (E × ℝ))
    (κ₁ κ₂ : ProbabilityTheory.Kernel E ℝ)
    [ProbabilityTheory.IsSFiniteKernel κ₁] [ProbabilityTheory.IsSFiniteKernel κ₂]
    (hk₁ : ∀ y, IsFiniteMeasure (κ₁ y)) (hk₂ : ∀ y, IsFiniteMeasure (κ₂ y))
    (h₁ : ν.compProd κ₁ = μ.toJordanDecomposition.posPart)
    (h₂ : ν.compProd κ₂ = μ.toJordanDecomposition.negPart)
    (hAC : μ.variation.fst ≪ ν) {J : Set (E × ℝ)} (hJ : μ.variation J = 0)
    {u : E × ℝ → ℝ} (p : ℝ)
    (hGood : ∀ᵐ y ∂ν, ∀ t, (y,t) ∉ J →
      (u (y,t) = (κ₁ y).real (Set.Iio t) - (κ₂ y).real (Set.Iio t)) ∧
        (κ₁ y).real {t} - (κ₂ y).real {t} = 0) :
    μ.variation (u ⁻¹' {p}) = 0 := by
  let w : E × ℝ → ℝ := fun x => (κ₁ x.1).real (Set.Iio x.2) - (κ₂ x.1).real (Set.Iio x.2)
  have hw : Measurable w := (mo389436_measurable_cdf κ₁).sub (mo389436_measurable_cdf κ₂)
  let N := toMeasurable μ.variation J
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hJN : J ⊆ N := subset_toMeasurable _ _
  have hN0 : μ.variation N = 0 := (measure_toMeasurable _).trans hJ
  let A := (w ⁻¹' {p}) \ N
  have hA : MeasurableSet A := (hw (measurableSet_singleton p)).diff hN
  have hAzero : μ.variation A = 0 := by
    apply mo389436_sliced_level ν μ κ₁ κ₂ hk₁ hk₂ h₁ h₂ hA p
    filter_upwards [hGood] with y hy t ht
    exact ⟨ht.1, (hy t (fun h => ht.2 (hJN h))).2⟩
  have hY : ∀ᵐ x ∂μ.variation, ∀ t, (x.1,t) ∉ J →
      (u (x.1,t) = (κ₁ x.1).real (Set.Iio t) - (κ₂ x.1).real (Set.Iio t)) ∧
        (κ₁ x.1).real {t} - (κ₂ x.1).real {t} = 0 :=
    ae_of_ae_map measurable_fst.aemeasurable (hAC.ae_le hGood)
  have hAe : (u ⁻¹' {p}) =ᵐ[μ.variation] A := by
    have hNae : ∀ᵐ x ∂μ.variation, x ∉ N := ae_iff.mpr (by simpa using hN0)
    filter_upwards [hNae, hY] with x hx hy
    have he := (hy x.2 (fun h => hx (hJN h))).1
    change (u x ∈ ({p} : Set ℝ)) = (w x ∈ ({p} : Set ℝ) ∧ x ∉ N)
    rw [he, and_iff_left hx]
  exact (measure_congr hAe).trans hAzero


noncomputable def mo389436_coordinateSplit (m : ℕ) (i : Fin (m + 1)) :
    Space (m + 1) ≃L[ℝ] (Space m × ℝ) :=
  let q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (ℝ × (Fin m → ℝ)) :=
    { (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).toEquiv with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).trans (q.toContinuousLinearEquiv)).trans
    ((ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
      (EuclideanSpace.equiv (Fin m) ℝ).symm).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ (Space m)))

theorem mo389436_coordinateSplit_apply (m : ℕ) (i : Fin (m + 1))
    (x : Space (m + 1)) :
    mo389436_coordinateSplit m i x =
      (WithLp.toLp 2 (fun j : Fin m => x.ofLp (i.succAbove j)), x.ofLp i) := by
  rfl

theorem mo389436_coordinateSplit_preserving (m : ℕ) (i : Fin (m + 1)) :
    MeasurePreserving (mo389436_coordinateSplit m i) volume
      ((volume : Measure (Space m)).prod (volume : Measure ℝ)) := by
  have h₀ := MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
    (PiLp.volume_preserving_toLp (Fin (m + 1)))
  have h₁ := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin m))
  have h₃ := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Space m)))
  exact h₃.comp (h₂.comp (h₁.comp h₀))

theorem mo389436_approx_congr {n : ℕ} {u v : Space n → ℝ}
    (h : u =ᵐ[volume] v) (x : Space n) (s : Set (Space n)) (a : ℝ) :
    IsApproximateLimitOn u x s a ↔ IsApproximateLimitOn v x s a := by
  unfold IsApproximateLimitOn
  have he (ε r : ℝ) :
      (volume : Measure (Space n)) (Metric.ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) =
        volume (Metric.ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) := by
    apply measure_congr
    filter_upwards [h] with y hy
    change ((y ∈ Metric.ball x r ∧ y ∈ s) ∧ ε ≤ |u y-a|) =
      ((y ∈ Metric.ball x r ∧ y ∈ s) ∧ ε ≤ |v y-a|)
    rw [hy]
  simp only [he]

theorem mo389436_cylinder_to_ball {m : ℕ} (e : Space (m + 1) ≃L[ℝ] Space m × ℝ)
    (he : MeasurePreserving e volume ((volume : Measure (Space m)).prod volume))
    {u : Space m × ℝ → ℝ} (hu : Measurable u) {x : Space (m + 1)}
    {s : Set (Space m × ℝ)} (hs : MeasurableSet s) (a : ℝ)
    (h : mo389436_CylinderLimit volume u (e x) s a) :
    IsApproximateLimitOn (u ∘ e) x (e ⁻¹' s) a := by
  intro ε hε
  let K := ‖e.toContinuousLinearMap‖ + 1
  let L := (‖e.symm.toContinuousLinearMap‖ + 1) * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let V : Measure (Space m × ℝ) := volume.prod volume
  let C (r : ℝ) : Set (Space m × ℝ) :=
    Metric.closedBall (e x).1 (K * r) ×ˢ Metric.closedBall (e x).2 (K * r)
  let A (r : ℝ) : Set (Space m × ℝ) := C r ∩ s ∩ {y | ε ≤ |u y - a|}
  have hC (r : ℝ) : MeasurableSet (C r) := measurableSet_closedBall.prod measurableSet_closedBall
  have hA (r : ℝ) : MeasurableSet (A r) :=
    ((hC r).inter hs).inter (measurableSet_le measurable_const (hu.sub measurable_const).abs)
  have hc : Tendsto (fun r : ℝ => K * r) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
      have hh := (hcont.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [mul_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hK hr
  have hT : Tendsto (fun r => V (A r) / V (C r))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Function.comp_def, C, A, V, Measure.prod_prod] using (h ε hε).comp hc
  let c : ℝ≥0∞ := (ENNReal.ofReal L) ^ (m + 1)
  have hc0 : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hL).ne'
  have hcTop : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hT' : Tendsto (fun r => (V (A r) / V (C r)) * c)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hT (Or.inr hcTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hforward : Metric.ball x r ⊆ e ⁻¹' C r := by
    intro z hz
    have hz' : ‖z - x‖ < r := Metric.mem_ball.mp hz
    have hb := e.toContinuousLinearMap.le_opNorm (z - x)
    change ‖e (z-x)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖z-x‖ at hb
    rw [map_sub] at hb
    have hdz : dist (e z) (e x) ≤ K * r := by
      rw [dist_eq_norm]
      apply hb.trans
      exact mul_le_mul (by dsimp [K]; linarith [norm_nonneg e.toContinuousLinearMap])
        hz'.le (norm_nonneg _) hK.le
    change (e z).1 ∈ Metric.closedBall (e x).1 (K*r) ∧
      (e z).2 ∈ Metric.closedBall (e x).2 (K*r)
    exact ⟨le_max_left _ _ |>.trans hdz, le_max_right _ _ |>.trans hdz⟩
  have hback : e ⁻¹' C r ⊆ Metric.closedBall x (L * r) := by
    intro z hz
    have hdz : ‖e z - e x‖ ≤ K * r := by
      rw [← dist_eq_norm]
      exact max_le hz.1 hz.2
    have hb := e.symm.toContinuousLinearMap.le_opNorm (e z - e x)
    change ‖e.symm (e z - e x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z - e x‖ at hb
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at hb
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn : ‖e.symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ + 1 := by linarith
    have hn' : 0 ≤ ‖e.symm.toContinuousLinearMap‖ + 1 := by positivity
    exact hb.trans ((mul_le_mul hn hdz (norm_nonneg _) hn').trans_eq (by dsimp [L]; ring))
  have hDom : (volume : Measure (Space (m+1)))
      (Metric.ball x r ∩ e ⁻¹' s ∩ {y | ε ≤ |(u ∘ e) y - a|}) ≤ V (A r) := by
    rw [← he.measure_preimage (hA r).nullMeasurableSet]
    exact measure_mono fun z hz => ⟨⟨hforward hz.1.1, hz.1.2⟩, hz.2⟩
  have hScale : (volume : Measure (Space (m+1))) (Metric.closedBall x (L * r)) =
      c * volume (Metric.ball x r) := by
    rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_mul hL.le, mul_pow]
    simp only [c, mul_assoc]
  have hDen : V (C r) ≤ c * (volume : Measure (Space (m+1))) (Metric.ball x r) := by
    rw [← he.measure_preimage (hC r).nullMeasurableSet, ← hScale]
    exact measure_mono hback
  refine (ENNReal.div_le_div_right hDom _).trans ?_
  calc
    V (A r) / volume (Metric.ball x r) =
        (V (A r) * c) / (volume (Metric.ball x r) * c) :=
      (ENNReal.mul_div_mul_right _ _ hc0 hcTop).symm
    _ ≤ (V (A r) * c) / V (C r) :=
      ENNReal.div_le_div_left (by simpa only [mul_comm] using hDen) _
    _ = V (A r) / V (C r) * c := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]


theorem mo389436_variation_mapRange {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : VectorMeasure X F) (L : F →L[ℝ] G) :
    (μ.mapRange L.toAddMonoidHom L.continuous).variation ≤ ‖L‖ₑ • μ.variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro S hS
  change ‖L (μ S)‖ₑ ≤ (‖L‖ₑ • μ.variation) S
  rw [Measure.smul_apply, smul_eq_mul]
  have h := ENNReal.ofReal_le_ofReal (L.le_opNorm (μ S))
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h
  exact h.trans (mul_le_mul' le_rfl (μ.enorm_measure_le_variation S))

theorem mo389436_integral_mapRange {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : VectorMeasure X F) [IsFiniteMeasure μ.variation] (L : F →L[ℝ] ℝ)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖f x‖ ≤ C) :
    (μ.mapRange L.toAddMonoidHom L.continuous).integral f (ContinuousLinearMap.lsmul ℝ ℝ) =
      L (μ.integral f (ContinuousLinearMap.lsmul ℝ ℝ)) := by
  classical
  let σ := μ.mapRange L.toAddMonoidHom L.continuous
  let _ : IsFiniteMeasure (‖L‖ₑ • μ.variation) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  let _ : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le (‖L‖ₑ • μ.variation)
    (mo389436_variation_mapRange μ L)
  have simple (g : SimpleFunc X ℝ) :
      σ.integral g (ContinuousLinearMap.lsmul ℝ ℝ) =
        L (μ.integral g (ContinuousLinearMap.lsmul ℝ ℝ)) := by
    let a (c : ℝ) := (g ⁻¹' {c}).indicator (fun _ => c)
    have hSum : ⇑g = fun x => ∑ c ∈ g.range, a c x := by
      funext x
      symm
      rw [Finset.sum_eq_single (g x)]
      · exact Set.indicator_of_mem (show x ∈ g ⁻¹' ({g x} : Set ℝ) from rfl) _
      · intro c hc hne
        exact Set.indicator_of_notMem (fun h => hne h.symm) _
      · exact fun h => (h (g.mem_range_self x)).elim
    have hm (c : ℝ) : MeasurableSet (g ⁻¹' {c}) := g.measurableSet_fiber c
    have hi (c : ℝ) : μ.Integrable (a c) := (integrable_const c).indicator (hm c)
    have hi' (c : ℝ) : σ.Integrable (a c) := (integrable_const c).indicator (hm c)
    rw [hSum, VectorMeasure.integral_finsetSum _ (fun c _ => hi' c),
      VectorMeasure.integral_finsetSum _ (fun c _ => hi c), map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [show a c = (g ⁻¹' {c}).indicator (fun _ => c) from rfl,
      VectorMeasure.integral_indicator_const _ (hm c), VectorMeasure.integral_indicator_const _ (hm c)]
    change c • L (μ (g ⁻¹' {c})) = L (c • μ (g ⁻¹' {c}))
    exact (L.map_smul c _).symm
  let S := Metric.closedBall (0 : ℝ) C
  have h0 : (0 : ℝ) ∈ S := Metric.mem_closedBall_self hC
  let g : ℕ → SimpleFunc X ℝ := SimpleFunc.approxOn f hf S 0 h0
  have ht (x : X) : Tendsto (fun k => g k x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure (by simpa [S, dist_zero_right] using hBound x))
  have hb (k : ℕ) (x : X) : ‖g k x‖ ≤ C := by
    have hmem : g k x ∈ S := SimpleFunc.approxOn_mem hf h0 k x
    simpa [S, dist_zero_right] using hmem
  have hμ : Tendsto (fun k => μ.integral (g k) (ContinuousLinearMap.lsmul ℝ ℝ)) atTop
      (𝓝 (μ.integral f (ContinuousLinearMap.lsmul ℝ ℝ))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (g k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (hb k)) (Eventually.of_forall ht)
  have hσ : Tendsto (fun k => σ.integral (g k) (ContinuousLinearMap.lsmul ℝ ℝ)) atTop
      (𝓝 (σ.integral f (ContinuousLinearMap.lsmul ℝ ℝ))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (g k).measurable.aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (hb k)) (Eventually.of_forall ht)
  exact tendsto_nhds_unique (hσ.congr fun k => simple (g k)) (L.continuous.continuousAt.tendsto.comp hμ)


def mo389436_SliceTraces {E : Type*} (v : E × ℝ → ℝ)
    (y : E) (t a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t δ),
    (s < t → |v (y,s) - a| < ε) ∧ (t < s → |v (y,s) - b| < ε)

theorem mo389436_product_tests {m : ℕ} (i : Fin (m + 1))
    {u : Space (m+1) → ℝ} (hu : Integrable u volume)
    {Du : VectorMeasure (Space (m+1)) (Space (m+1))} (hWeak : HasFiniteWeakDerivative u Du)
    {v : Space m × ℝ → ℝ} (hEq : u =ᵐ[volume] v ∘ mo389436_coordinateSplit m i) :
    let e := mo389436_coordinateSplit m i
    let P : Space (m+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
    let μ := (Du.mapRange P.toAddMonoidHom P.continuous).map e
    ∀ (φ : Space m → ℝ) (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ENat) φ →
      HasCompactSupport φ → ContDiff ℝ (⊤ : ENat) ψ → HasCompactSupport ψ →
      μ.integral (fun x => φ x.1 * ψ x.2) (ContinuousLinearMap.lsmul ℝ ℝ) =
        -(∫ x, φ x.1 * (v x * deriv ψ x.2) ∂(volume : Measure (Space m)).prod volume) := by
  dsimp only
  intro φ ψ hφ hφc hψ hψc
  let _ := hWeak.1
  let e := mo389436_coordinateSplit m i
  let L : Space (m+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
  let f : Space m × ℝ → ℝ := fun x => φ x.1 * ψ x.2
  let g := f ∘ e
  have hf : ContDiff ℝ (⊤ : ENat) f := (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro (hφc.isCompact.prod hψc.isCompact)
    intro x hx
    by_contra hn
    apply hx
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hn), subset_tsupport _ (right_ne_zero_of_mul hn)⟩
  have hg : ContDiff ℝ (⊤ : ENat) g := hf.comp e.contDiff
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (hfc.isCompact.image e.symm.continuous)
    intro x hx
    by_contra hn
    apply hx
    exact ⟨e x, subset_tsupport _ hn, e.symm_apply_apply _⟩
  let b := EuclideanSpace.single i (1 : ℝ)
  have hb : e b = (0,1) := by
    rw [mo389436_coordinateSplit_apply]
    apply Prod.ext
    · ext j
      simp only [b, EuclideanSpace.single_apply, Fin.succAbove_ne, if_false]
      rfl
    · simp [b, EuclideanSpace.single_apply]
  have hPoint (x : Space (m+1)) : L (gradient g x) = φ (e x).1 * deriv ψ (e x).2 := by
    let line : ℝ → Space (m+1) := fun s => x + s • b
    have hline : HasDerivAt line b 0 := by
      change HasDerivAt ((fun _ : ℝ => x) + (fun s : ℝ => s • b)) b (0 : ℝ)
      simpa only [line, id, one_smul, zero_add] using
        (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const b)
    have hval : g ∘ line = fun s => φ (e x).1 * ψ ((e x).2 + s) := by
      funext s
      simp [g, f, line, map_add, map_smul, hb]
    have hleft := (hg.differentiable (by simp) (line 0)).hasFDerivAt.comp_hasDerivAt 0 hline
    have hright : HasDerivAt (fun s => φ (e x).1 * ψ ((e x).2 + s))
        (φ (e x).1 * deriv ψ (e x).2) 0 := by
      let z : ℝ → ℝ := (fun _ => (e x).2) + id
      have hz : HasDerivAt z 1 0 := by
        simpa [z] using (hasDerivAt_const (0 : ℝ) (e x).2).add (hasDerivAt_id (0 : ℝ))
      have ht : HasDerivAt ψ (deriv ψ (e x).2) (z 0) := by
        simpa [z] using (hψ.differentiable (by simp) (e x).2).hasDerivAt
      change HasDerivAt (fun s => φ (e x).1 * (ψ ∘ z) s) _ 0
      simpa only [mul_one] using (ht.comp (0 : ℝ) hz).const_mul (φ (e x).1)
    have hdiff := hleft.deriv
    rw [hval, hright.deriv] at hdiff
    have hc : line 0 = x := by simp [line]
    rw [hc] at hdiff
    rw [hdiff, ← inner_gradient_left, real_inner_comm b (gradient g x),
      EuclideanSpace.inner_single_left]
    simp [L]
  have hGcont : Continuous (gradient g) := (InnerProductSpace.toDual ℝ (Space (m+1))).symm.continuous.comp
    (hg.continuous_fderiv (by simp))
  have hGcpt : HasCompactSupport (gradient g) :=
    (hgc.fderiv ℝ).comp_left (InnerProductSpace.toDual ℝ (Space (m+1))).symm.map_zero
  obtain ⟨C, hC⟩ := hGcpt.exists_bound_of_continuous hGcont
  have hI : Integrable (fun x => u x • gradient g x) volume := by
    apply (hu.norm.const_mul C).mono' (hu.aestronglyMeasurable.smul hGcont.aestronglyMeasurable)
    filter_upwards with x
    change ‖u x • gradient g x‖ ≤ C * ‖u x‖
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have hGrad := congrArg L (hWeak.2 g hg hgc)
  rw [← L.integral_comp_comm hI, map_neg] at hGrad
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  let σ := Du.mapRange L.toAddMonoidHom L.continuous
  have hMap : (σ.map e).integral f (ContinuousLinearMap.lsmul ℝ ℝ) =
      σ.integral g (ContinuousLinearMap.lsmul ℝ ℝ) :=
    VectorMeasure.integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
  have hProj : σ.integral g (ContinuousLinearMap.lsmul ℝ ℝ) =
      L (Du.integral g (ContinuousLinearMap.lsmul ℝ ℝ)) :=
    mo389436_integral_mapRange Du L hg.continuous.measurable ((norm_nonneg _).trans (hM 0)) hM
  have hEqI : (∫ x, L (u x • gradient g x)) =
      ∫ x, φ x.1 * (v x * deriv ψ x.2) ∂(volume : Measure (Space m)).prod volume := by
    rw [← (mo389436_coordinateSplit_preserving m i).integral_comp
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    change u x = v (e x) at hx
    simp only [map_smul, hPoint, smul_eq_mul, Function.comp_apply]
    rw [hx]
    ring
  exact hMap.trans (hProj.trans (by linarith only [hGrad,hEqI]))

theorem mo389436_coordinate_locality {m : ℕ} (i : Fin (m + 1))
    {u : Space (m+1) → ℝ} (hu : Integrable u volume)
    {Du : VectorMeasure (Space (m+1)) (Space (m+1))} (hWeak : HasFiniteWeakDerivative u Du)
    (hJump : Du.variation (approximateJumpSet u) = 0)
    (hPrecise : IsPreciseRepresentative u)
    (hLift : ∀ (v : Space m × ℝ → ℝ), Measurable v →
      u =ᵐ[volume] v ∘ mo389436_coordinateSplit m i →
      ∀ᵐ y ∂volume, ∀ t a b, a ≠ b → mo389436_SliceTraces v y t a b →
        (mo389436_coordinateSplit m i).symm (y,t) ∈ approximateJumpSet u)
    (p : ℝ) :
    let P : Space (m+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
    (Du.mapRange P.toAddMonoidHom P.continuous).variation (u ⁻¹' {p}) = 0 := by
  let _ := hWeak.1
  let e := mo389436_coordinateSplit m i
  let L : Space (m+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
  let σ := Du.mapRange L.toAddMonoidHom L.continuous
  let _ : IsFiniteMeasure (‖L‖ₑ • Du.variation) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  let _ : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le (‖L‖ₑ • Du.variation)
    (mo389436_variation_mapRange Du L)
  let μ : SignedMeasure (Space m × ℝ) := σ.map e
  let _ : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le (Measure.map e σ.variation)
    VectorMeasure.variation_map_le
  let ν : Measure (Space m) := volume
  let U := u ∘ e.symm
  let v := hu.aemeasurable.mk u ∘ e.symm
  have he := mo389436_coordinateSplit_preserving m i
  have he' := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  have hv : Measurable v := hu.aemeasurable.measurable_mk.comp e.symm.continuous.measurable
  have hEq : u =ᵐ[volume] v ∘ e := by
    filter_upwards [hu.aemeasurable.ae_eq_mk] with x hx
    simpa [v] using hx
  have hInt : Integrable v (ν.prod volume) :=
    he'.integrable_comp_of_integrable (hu.congr hu.aemeasurable.ae_eq_mk)
  have hTest := mo389436_product_tests i hu hWeak hEq
  have hAC := mo389436_product_weak_ac ν hInt μ hTest
  have hAC₁ : μ.toJordanDecomposition.posPart.fst ≪ ν := by
    apply (Measure.absolutelyContinuous_of_le ?_).trans hAC
    rw [mo389436_signed_variation, Measure.fst_add]
    exact Measure.le_add_right le_rfl
  have hAC₂ : μ.toJordanDecomposition.negPart.fst ≪ ν := by
    apply (Measure.absolutelyContinuous_of_le ?_).trans hAC
    rw [mo389436_signed_variation, Measure.fst_add]
    exact Measure.le_add_left le_rfl
  obtain ⟨κ₁, κ₁sf, hk₁, hk₁eq⟩ := mo389436_kernel_disintegrate ν _ hAC₁
  obtain ⟨κ₂, κ₂sf, hk₂, hk₂eq⟩ := mo389436_kernel_disintegrate ν _ hAC₂
  let _ : ProbabilityTheory.IsSFiniteKernel κ₁ := κ₁sf
  let _ : ProbabilityTheory.IsSFiniteKernel κ₂ := κ₂sf
  have hCdf := mo389436_product_weak_slices ν hInt μ κ₁ κ₂ hk₁ hk₂ hk₁eq hk₂eq hTest
  let J := e.symm ⁻¹' toMeasurable Du.variation (approximateJumpSet u)
  have hJM : MeasurableSet J :=
    e.symm.continuous.measurable (measurableSet_toMeasurable _ _)
  have hJ0 : μ.variation J = 0 := by
    apply le_antisymm ?_ zero_le
    refine (VectorMeasure.variation_map_le J).trans ?_
    rw [Measure.map_apply e.continuous.measurable hJM]
    have heq : e ⁻¹' J = toMeasurable Du.variation (approximateJumpSet u) := by
      ext x
      simp [J]
    rw [heq]
    have h := mo389436_variation_mapRange Du L (toMeasurable Du.variation (approximateJumpSet u))
    simpa [σ, Measure.smul_apply, measure_toMeasurable, hJump] using h
  have hLevel : μ.variation (U ⁻¹' {p}) = 0 := by
    apply mo389436_sliced_level_outer ν μ κ₁ κ₂ hk₁ hk₂ hk₁eq hk₂eq hAC hJ0 p
    have hcyl := mo389436_continuous_slice_cylinder ν hv
    filter_upwards [hcyl, hCdf, hLift v hv hEq] with y hy hslice hj t ht
    let _ := hk₁ y
    let _ := hk₂ y
    let D : SignedMeasure ℝ := (κ₁ y).toSignedMeasure - (κ₂ y).toSignedMeasure
    let _ : IsFiniteMeasure D.variation := by
      rw [mo389436_signed_variation]
      infer_instance
    have hD (A : Set ℝ) (hA : MeasurableSet A) : D A = (κ₁ y).real A - (κ₂ y).real A := by
      simp only [D, VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA]
    have hV : ∀ᵐ s ∂volume, v (y,s) = D (Set.Iio s) :=
      hslice.mono fun s hs => hs.trans (hD _ measurableSet_Iio).symm
    have hAtom : D {t} = 0 := by
      by_contra hne
      have htr : mo389436_SliceTraces v y t (D (Set.Iio t)) (D (Set.Iic t)) := by
        intro ε hε
        obtain ⟨δ, hδ, h₁, h₂⟩ := mo389436_cdf_traces D t ε hε
        refine ⟨δ,hδ,?_⟩
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        filter_upwards [hV] with s hs hst
        rw [hs]
        exact ⟨fun h => h₁ s hst h.le, h₂ s hst⟩
      have hj' := hj t _ _ (by
        intro heq
        have h := mo389436_cdf_atom (μ := D) t
        rw [heq, sub_self] at h
        exact hne h.symm) htr
      exact ht (subset_toMeasurable _ _ hj')
    refine ⟨?_, (hD _ (measurableSet_singleton t)).symm.trans hAtom⟩
    have hApprox := hy t (D (Set.Iio t)) (mo389436_ae_cdf_continuous_slice D hV hAtom)
    have hA := mo389436_cylinder_to_ball e he hv (x := e.symm (y,t))
      MeasurableSet.univ (D (Set.Iio t)) (by simpa only [e.apply_symm_apply] using hApprox)
    rw [Set.preimage_univ] at hA
    have heq := hPrecise _ _ ((mo389436_approx_congr hEq _ _ _).mpr hA)
    exact heq.trans (hD _ measurableSet_Iio)
  let T := toMeasurable μ.variation (U ⁻¹' {p})
  have hTM : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : μ.variation T = 0 := (measure_toMeasurable _).trans hLevel
  have hBack : μ.map e.symm = σ := by
    ext A hA
    rw [VectorMeasure.map_apply _ e.symm.continuous.measurable hA, VectorMeasure.map_apply _
      e.continuous.measurable (e.symm.continuous.measurable hA)]
    congr 1
    ext x
    simp
  change σ.variation (u ⁻¹' {p}) = 0
  apply measure_mono_null (t := e ⁻¹' T) ?_ ?_
  · intro x hx
    apply subset_toMeasurable μ.variation (U ⁻¹' {p})
    change u (e.symm (e x)) ∈ ({p} : Set ℝ)
    change u x ∈ ({p} : Set ℝ) at hx
    simpa only [e.symm_apply_apply] using hx
  · rw [← hBack]
    apply le_antisymm ?_ zero_le
    refine (VectorMeasure.variation_map_le _).trans_eq ?_
    rw [Measure.map_apply e.symm.continuous.measurable (e.continuous.measurable hTM)]
    have heq : e.symm ⁻¹' (e ⁻¹' T) = T := by ext x; simp
    rw [heq, hT0]


def mo389436_ApproxAffineAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (h : E → ℝ) (y : E) (L : E →L[ℝ] ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩
    {z | ε * r ≤ |h z - h y - L (z - y)|}) / ν (Metric.closedBall y r))
    (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)

theorem mo389436_graph_side_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SFinite ν]
    {u : E × ℝ → ℝ} (hu : Measurable u) {h : E → ℝ} (hh : Measurable h)
    {y : E} (t a k : ℝ) (hk : k = 1 ∨ k = -1) (ht : h y = t)
    {L : E →L[ℝ] ℝ} (hL : mo389436_ApproxAffineAt ν h y L)
    (hNear : ∀ ε > 0, ∃ (R : ℝ) (S : Set E), 0 < R ∧ MeasurableSet S ∧
      Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩ Sᶜ) / ν (Metric.closedBall y r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) ∧
      ∀ z ∈ S, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
        0 < k * (s - h z) → |u (z,s) - a| < ε) :
    mo389436_CylinderLimit ν u (y,t)
      {w | 0 < k * (w.2 - (t + L (w.1 - y)))} a := by
  intro ε hε
  obtain ⟨R, S, hR, hS, hSD, hCl⟩ := hNear ε hε
  apply tendsto_order.mpr
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, ?_⟩
  intro η hη
  let η' := min η 1
  have hη' : 0 < η' := lt_min hη zero_lt_one
  have hη'top : η' ≠ ∞ := ne_of_lt ((min_le_right η 1).trans_lt ENNReal.one_lt_top)
  let δ := η'.toReal / 4
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hη'.ne' hη'top) (by norm_num)
  have hδcmp : ENNReal.ofReal (3 * δ) < η := by
    refine lt_of_lt_of_le ?_ (min_le_left η 1)
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hη'top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    dsimp [δ]
    linarith [ENNReal.toReal_pos hη'.ne' hη'top]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR),
    hSD.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ)),
    (hL δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))]
    with r hr hrr hDS hDA
  have hr' : 0 < r := hr
  let V := ν.prod (volume : Measure ℝ)
  let B := Metric.closedBall y r
  let C := Metric.closedBall t r
  let D : Set E := {z | δ * r ≤ |h z - h y - L (z - y)|}
  have hD : MeasurableSet D := measurableSet_le measurable_const
    ((hh.sub measurable_const).sub (L.continuous.measurable.comp
      (measurable_id.sub measurable_const))).abs
  let φ : E → ℝ := fun z => t + L (z - y)
  have hφ : Continuous φ := continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
  let H : Set (E × ℝ) :=
    ((B ×ˢ C) ∩ {w | 0 < k * (w.2 - φ w.1)}) ∩ {w | ε ≤ |u w - a|}
  have hH : MeasurableSet H :=
    ((measurableSet_closedBall.prod measurableSet_closedBall).inter
      (measurableSet_lt measurable_const (measurable_const.mul
        (measurable_snd.sub (hφ.measurable.comp measurable_fst))))).inter
      (measurableSet_le measurable_const (hu.sub measurable_const).abs)
  let W : Set (E × ℝ) := {w | w.1 ∈ B ∧ |w.2 - φ w.1| ≤ δ * r}
  have hW : MeasurableSet W := (measurable_fst measurableSet_closedBall).inter
    (measurableSet_le (measurable_snd.sub (hφ.measurable.comp measurable_fst)).abs measurable_const)
  let N := (H ∩ (Prod.fst ⁻¹' (S \ D))) \ W
  have hN : MeasurableSet N := (hH.inter (measurable_fst (hS.diff hD))).diff hW
  have hN0 : V N = 0 := by
    rw [Measure.prod_apply hN]
    have hsec (z : E) : volume (Prod.mk z ⁻¹' N) = 0 := by
      by_cases hz : z ∈ S \ D
      · have hb := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (hCl z hz.1)
        have hbad : ∀ᵐ s ∂volume, s ∉ Prod.mk z ⁻¹' N := by
          filter_upwards [hb] with s hs hmem
          have hC : s ∈ C := hmem.1.1.1.1.2
          have hB : z ∈ B := hmem.1.1.1.1.1
          have hside : 0 < k * (s - φ z) := hmem.1.1.1.2
          have hwrong : ε ≤ |u (z,s) - a| := hmem.1.1.2
          have habs : δ * r < |s - φ z| :=
            lt_of_not_ge (fun h => hmem.2 ⟨hB,h⟩)
          have hlin : |h z - φ z| < δ * r := by
            have hh' : |h z - h y - L (z - y)| < δ * r := lt_of_not_ge hz.2
            rw [ht, show h z - t - L (z - y) = h z - φ z by dsimp [φ]; ring] at hh'
            exact hh'
          have hs' : 0 < k * (s - h z) := by
            rcases hk with h | h <;> rw [h] at hside ⊢
            · rw [one_mul] at hside ⊢
              rw [abs_of_pos hside] at habs
              linarith [(abs_lt.mp hlin).2]
            · have hh' : s - φ z < 0 := by linarith
              rw [abs_of_neg hh'] at habs
              linarith [(abs_lt.mp hlin).1]
          exact hwrong.not_gt (hs ((Metric.closedBall_subset_ball hrr) hC) hs')
        simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hbad
      · have he : Prod.mk z ⁻¹' N = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun s hs => hz hs.1.2
        rw [he, measure_empty]
    simp only [hsec, lintegral_zero]
  have hDom : V H ≤ ν (B ∩ Sᶜ) * volume C + ν (B ∩ D) * volume C + V W := by
    have hsub : H ⊆ N ∪ (((B ∩ Sᶜ) ×ˢ C ∪ (B ∩ D) ×ˢ C) ∪ W) := by
      intro z hz
      by_cases hWz : z ∈ W
      · exact Or.inr (Or.inr hWz)
      by_cases hSz : z.1 ∈ S
      · by_cases hDz : z.1 ∈ D
        · exact Or.inr (Or.inl (Or.inr ⟨⟨hz.1.1.1,hDz⟩,hz.1.1.2⟩))
        · exact Or.inl ⟨⟨hz, hSz, hDz⟩, hWz⟩
      · exact Or.inr (Or.inl (Or.inl ⟨⟨hz.1.1.1,hSz⟩,hz.1.1.2⟩))
    apply (measure_mono hsub).trans ((measure_union_le _ _).trans _)
    rw [hN0, zero_add]
    refine (measure_union_le _ _).trans ?_
    apply add_le_add_left
    refine (measure_union_le _ _).trans_eq ?_
    rw [Measure.prod_prod, Measure.prod_prod]
  have hWDom : V W ≤ ν B * ENNReal.ofReal (2 * (δ * r)) := by
    rw [Measure.prod_apply hW]
    have hBound (z : E) :
        volume (Prod.mk z ⁻¹' W) ≤ B.indicator (fun _ => ENNReal.ofReal (2 * (δ * r))) z := by
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz, ← Real.volume_closedBall (φ z)]
        exact measure_mono fun s hs => by
          simpa only [Metric.mem_closedBall, Real.dist_eq] using hs.2
      · rw [Set.indicator_of_notMem hz]
        have he : Prod.mk z ⁻¹' W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hs => hz hs.1
        rw [he, measure_empty]
    refine (lintegral_mono hBound).trans_eq ?_
    rw [lintegral_indicator measurableSet_closedBall, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hB0 : ν B ≠ 0 :=
    (ne_of_gt (lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos ν ⟨y, Metric.mem_ball_self hr'⟩)
      (measure_mono Metric.ball_subset_closedBall)))
  have hBTop : ν B ≠ ∞ := by
    have hc : IsCompact B := isCompact_closedBall y r
    exact hc.measure_lt_top.ne
  have hC0 : (volume : Measure ℝ) C ≠ 0 := by
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * r)).ne'
  have hCTop : (volume : Measure ℝ) C ≠ ∞ := by
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  have hδratio : (ν B * ENNReal.ofReal (2 * (δ * r))) /
      (ν B * (volume : Measure ℝ) C) = ENNReal.ofReal δ := by
    rw [mul_comm (ν B) (ENNReal.ofReal (2*(δ*r))), mul_comm (ν B) ((volume : Measure ℝ) C),
      ENNReal.mul_div_mul_right _ _ hB0 hBTop,
      Real.volume_closedBall]
    rw [show 2 * (δ * r) = δ * (2 * r) by ring, ENNReal.ofReal_mul hδ.le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * r)).ne'
        ENNReal.ofReal_ne_top]
  change V H / (ν B * (volume : Measure ℝ) C) < η
  calc
    _ ≤ (ν (B ∩ Sᶜ) * volume C + ν (B ∩ D) * volume C +
        ν B * ENNReal.ofReal (2 * (δ * r))) / (ν B * volume C) :=
      ENNReal.div_le_div_right (hDom.trans (add_le_add_right hWDom _)) _
    _ = ν (B ∩ Sᶜ) / ν B + ν (B ∩ D) / ν B + ENNReal.ofReal δ := by
      rw [ENNReal.add_div, ENNReal.add_div, hδratio, ENNReal.mul_div_mul_right _ _ hC0 hCTop,
        ENNReal.mul_div_mul_right _ _ hC0 hCTop]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
      add_le_add_left (add_le_add hDS.le hDA.le) _
    _ = ENNReal.ofReal (3 * δ) := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
      congr 1
      ring
    _ < η := hδcmp


theorem mo389436_height_side_density {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (ν : Measure E) [IsLocallyFiniteMeasure ν]
    [IsUnifLocDoublingMeasure ν] {v : E × ℝ → ℝ} (hv : Measurable v)
    {h : E → ℝ} (hh : Measurable h) (k : ℝ) :
    ∀ᵐ y ∂ν, ∀ t a : ℝ, h y = t →
      (∀ ε > 0, ∃ R > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
        0 < k * (s - t) → |v (y,s) - a| < ε) →
      ∀ ε > 0, ∃ (R : ℝ) (S : Set E), 0 < R ∧ MeasurableSet S ∧
        Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩ Sᶜ) / ν (Metric.closedBall y r))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) ∧
        ∀ z ∈ S, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
          0 < k * (s - h z) → |v (z,s) - a| < ε := by
  let Q := (ℚ × ℚ) × (ℚ × ℚ)
  let Bad (q : Q) : Set (E × ℝ) :=
    {z | (z.2 ∈ Set.Icc (q.1.1 : ℝ) (q.1.2 : ℝ) ∧ 0 < k * (z.2 - h z.1)) ∧
      v z ∉ Set.Icc (q.2.1 : ℝ) (q.2.2 : ℝ)}
  have hBad (q : Q) : MeasurableSet (Bad q) :=
    ((measurable_snd measurableSet_Icc).inter (measurableSet_lt measurable_const
      (measurable_const.mul (measurable_snd.sub (hh.comp measurable_fst))))).inter
      (hv measurableSet_Icc.compl)
  let S (q : Q) : Set E := {z | volume (Prod.mk z ⁻¹' Bad q) = 0}
  have hS (q : Q) : MeasurableSet (S q) :=
    (measurable_measure_prodMk_left (ν := volume) (hBad q)) (measurableSet_singleton _)
  have hc : ∀ᵐ y ∂ν, ∀ q : Q, y ∈ S q →
      Tendsto (fun r : ℝ => ν (Metric.closedBall y r ∩ (S q)ᶜ) / ν (Metric.closedBall y r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    ae_all_iff.mpr fun q => mo389436_ae_closedBall_density_compl ν (hS q)
  filter_upwards [hc] with y hy t a hyt ha ε hε
  obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (show a - ε < a by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show a < a + ε by linarith)
  have he : 0 < min (a - (l : ℝ)) ((r : ℝ) - a) :=
    lt_min (sub_pos.mpr hl₂) (sub_pos.mpr hr₁)
  obtain ⟨δ, hδ, htSlice⟩ := ha _ he
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn (show t - δ < t by linarith)
  obtain ⟨d, hd₁, hd₂⟩ := exists_rat_btwn (show t < t + δ by linarith)
  let q : Q := ((c,d),(l,r))
  have hI : Set.Icc (c : ℝ) (d : ℝ) ⊆ Metric.ball t δ := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hyS : y ∈ S q := by
    have hgood := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp htSlice
    have hAe : ∀ᵐ z ∂volume, z ∉ Prod.mk y ⁻¹' Bad q := by
      filter_upwards [hgood] with z hz hzBad
      change (z ∈ Set.Icc (c : ℝ) (d : ℝ) ∧ 0 < k * (z - h y)) ∧
        v (y,z) ∉ Set.Icc (l : ℝ) (r : ℝ) at hzBad
      have hside := hzBad.1.2
      rw [hyt] at hside
      have hh := hz (hI hzBad.1.1) hside
      have hh₁ := (abs_lt.mp (hh.trans_le (min_le_left _ _))).1
      have hh₂ := (abs_lt.mp (hh.trans_le (min_le_right _ _))).2
      exact hzBad.2 ⟨by linarith, by linarith⟩
    change volume (Prod.mk y ⁻¹' Bad q) = 0
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAe
  let R := min (t - (c : ℝ)) ((d : ℝ) - t)
  have hR : 0 < R := lt_min (sub_pos.mpr hc₂) (sub_pos.mpr hd₁)
  refine ⟨R, S q, hR, hS q, hy q hyS, ?_⟩
  intro z hz
  have hn : ∀ᵐ s ∂volume, s ∉ Prod.mk z ⁻¹' Bad q := by
    apply ae_iff.mpr
    change volume (Prod.mk z ⁻¹' Bad q) = 0 at hz
    simpa only [not_not, Set.ofPred_mem_eq] using hz
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hn] with s hbad hs hside
  have hs' := abs_lt.mp (show |s-t| < R from by simpa [Metric.mem_ball, Real.dist_eq] using hs)
  have hst : s ∈ Set.Icc (c : ℝ) (d : ℝ) := by
    constructor <;> linarith [show R ≤ t - (c : ℝ) from min_le_left _ _,
      show R ≤ (d : ℝ) - t from min_le_right _ _]
  have hval : v (z,s) ∈ Set.Icc (l : ℝ) (r : ℝ) := by
    by_contra hval
    exact hbad ⟨⟨hst,hside⟩,hval⟩
  exact abs_lt.mpr ⟨by linarith [hval.1], by linarith [hval.2]⟩

noncomputable def mo389436_clip (a b z : ℝ) : ℝ := min 1 (max 0 ((z - a) / (b - a)))

theorem mo389436_clip_cont (a b : ℝ) : Continuous (mo389436_clip a b) := by
  unfold mo389436_clip
  fun_prop

theorem mo389436_clip_zero {a b z : ℝ} (hab : a < b) (hz : z ≤ a) :
    mo389436_clip a b z = 0 := by
  rw [mo389436_clip, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz)
    (sub_nonneg.mpr hab.le)), min_eq_right zero_le_one]

theorem mo389436_clip_one {a b z : ℝ} (hab : a < b) (hz : b ≤ z) :
    mo389436_clip a b z = 1 := by
  rw [mo389436_clip, min_eq_left]
  refine le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr hab)).mpr ?_)
  linarith

noncomputable def mo389436_height {E : Type*} (v : E × ℝ → ℝ)
    (k l r a b : ℚ) (y : E) : ℝ :=
  (r : ℝ) - ∫ s in Set.Icc (l : ℝ) (r : ℝ), mo389436_clip a b ((k : ℝ) * v (y,s))

theorem mo389436_height_meas {E : Type*} [MeasurableSpace E] {v : E × ℝ → ℝ}
    (hv : Measurable v) (k l r a b : ℚ) : Measurable (mo389436_height v k l r a b) := by
  have h : Measurable (fun z : E × ℝ => mo389436_clip a b ((k : ℝ) * v z)) :=
    (mo389436_clip_cont _ _).measurable.comp (measurable_const.mul hv)
  exact measurable_const.sub (h.stronglyMeasurable.integral_prod_right
    (ν := (volume : Measure ℝ).restrict (Set.Icc (l : ℝ) (r : ℝ)))).measurable

theorem mo389436_height_eq {E : Type*} {v : E × ℝ → ℝ} {y : E} {t : ℝ}
    {k l r a b : ℚ} (hl : (l : ℝ) < t) (hr : t < (r : ℝ)) (hab : (a : ℝ) < b)
    (hStep : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Set.Icc (l : ℝ) (r : ℝ)),
      (s < t → (k : ℝ) * v (y,s) ≤ a) ∧ (t < s → (b : ℝ) ≤ (k : ℝ) * v (y,s))) :
    mo389436_height v k l r a b y = t := by
  have hne : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Set.Icc (l : ℝ) (r : ℝ)), s ≠ t := by
    apply ae_iff.mpr
    simp
  have hEq : (fun s => mo389436_clip a b ((k : ℝ) * v (y,s))) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Icc (l : ℝ) (r : ℝ))]
      (Set.Ioi t).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hStep, hne] with s hs hst
    rcases lt_or_gt_of_ne hst with h | h
    · rw [mo389436_clip_zero hab (hs.1 h), Set.indicator_of_notMem (show s ∉ Set.Ioi t from h.not_gt)]
    · rw [mo389436_clip_one hab (hs.2 h), Set.indicator_of_mem (show s ∈ Set.Ioi t from h)]
  have heq : Set.Ioi t ∩ Set.Icc (l : ℝ) (r : ℝ) = Set.Ioc t (r : ℝ) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, (hl.trans h.1).le, h.2⟩⟩
  rw [mo389436_height, integral_congr_ae hEq, integral_indicator measurableSet_Ioi,
    setIntegral_const, Measure.real, Measure.restrict_apply measurableSet_Ioi,
    heq, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.le),
    smul_eq_mul, mul_one]
  ring

theorem mo389436_jump_cylinders {m : ℕ} {v : Space m × ℝ → ℝ} (hv : Measurable v)
    (hAffine : ∀ k l r a b : ℚ, ∀ᵐ y ∂volume,
      ∃ L : Space m →L[ℝ] ℝ, mo389436_ApproxAffineAt volume (mo389436_height v k l r a b) y L) :
    ∀ᵐ y ∂volume, ∀ t a b, a ≠ b → mo389436_SliceTraces v y t a b →
      ∃ L : Space m →L[ℝ] ℝ,
        mo389436_CylinderLimit volume v (y,t) {z | z.2 < t + L (z.1-y)} a ∧
        mo389436_CylinderLimit volume v (y,t) {z | t + L (z.1-y) < z.2} b := by
  let Q := ℚ × ℚ × ℚ × ℚ × ℚ
  have hAll : ∀ᵐ y ∂volume, ∀ q : Q,
      let h := mo389436_height v q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      (∃ L : Space m →L[ℝ] ℝ, mo389436_ApproxAffineAt volume h y L) ∧
      ∀ k : Bool, ∀ t a : ℝ, h y = t →
        (∀ ε > 0, ∃ R > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
          0 < (if k then (1:ℝ) else -1) * (s - t) → |v (y,s) - a| < ε) →
        ∀ ε > 0, ∃ (R : ℝ) (S : Set (Space m)), 0 < R ∧ MeasurableSet S ∧
          Tendsto (fun r : ℝ => volume (Metric.closedBall y r ∩ Sᶜ) / volume (Metric.closedBall y r))
            (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) ∧
          ∀ z ∈ S, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
            0 < (if k then (1:ℝ) else -1) * (s - h z) → |v (z,s) - a| < ε := by
    apply ae_all_iff.mpr
    rintro ⟨j,l,r,a,b⟩
    have h := ae_all_iff.mpr (fun k : Bool => mo389436_height_side_density
      volume hv (mo389436_height_meas hv j l r a b) (if k then 1 else -1))
    exact (hAffine j l r a b).and h
  filter_upwards [hAll] with y hy t a b hab htr
  let j : ℚ := if a < b then 1 else -1
  have hja : (j : ℝ) * a < (j : ℝ) * b := by
    by_cases h : a < b
    · simpa [j,h] using h
    · have hba := lt_of_le_of_ne (le_of_not_gt h) hab.symm
      simpa [j,h] using hba
  have hjabs (x : ℝ) : |(j : ℝ) * x| = |x| := by
    by_cases h : a < b <;> simp [j,h]
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn hja
  obtain ⟨d, hd₁, hd₂⟩ := exists_rat_btwn hc₂
  let ε := min ((c : ℝ) - (j : ℝ) * a) ((j : ℝ) * b - (d : ℝ))
  have hε : 0 < ε := lt_min (sub_pos.mpr hc₁) (sub_pos.mpr hd₂)
  obtain ⟨R, hR, hClose⟩ := htr ε hε
  obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (show t-R < t by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show t < t+R by linarith)
  let h := mo389436_height v j l r c d
  have hval : h y = t := by
    apply mo389436_height_eq hl₂ hr₁ hd₁
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hClose] with s hs hsI
    have hsB : s ∈ Metric.ball t R := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hsI.1, hsI.2]
    constructor
    · intro hst
      have h := (hs hsB).1 hst
      have h' : |(j : ℝ) * v (y,s) - (j : ℝ) * a| < ε := by rw [← mul_sub, hjabs]; exact h
      exact le_of_lt (by linarith [(abs_lt.mp h').2, show ε ≤ (c : ℝ) - (j : ℝ) * a from min_le_left _ _])
    · intro hst
      have h := (hs hsB).2 hst
      have h' : |(j : ℝ) * v (y,s) - (j : ℝ) * b| < ε := by rw [← mul_sub, hjabs]; exact h
      exact le_of_lt (by linarith [(abs_lt.mp h').1, show ε ≤ (j : ℝ) * b - (d : ℝ) from min_le_right _ _])
  obtain ⟨⟨L,hL⟩, hDensity⟩ := hy (j,l,r,c,d)
  have hLeft : ∀ ε > 0, ∃ R > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
      0 < (-1 : ℝ) * (s - t) → |v (y,s) - a| < ε := by
    intro ε hε
    obtain ⟨R,hR,ht⟩ := htr ε hε
    exact ⟨R,hR,ht.mono fun s hs h => hs.1 (by linarith)⟩
  have hRight : ∀ ε > 0, ∃ R > 0, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Metric.ball t R),
      0 < (1 : ℝ) * (s - t) → |v (y,s) - b| < ε := by
    intro ε hε
    obtain ⟨R,hR,ht⟩ := htr ε hε
    exact ⟨R,hR,ht.mono fun s hs h => hs.2 (by linarith)⟩
  refine ⟨L, ?_, ?_⟩
  · have hh := mo389436_graph_side_cylinder volume hv (mo389436_height_meas hv j l r c d)
      t a (-1) (Or.inr rfl) hval hL (hDensity false t a hval hLeft)
    have he : {z : Space m × ℝ | 0 < (-1:ℝ) * (z.2 - (t + L (z.1-y)))} =
        {z | z.2 < t + L (z.1-y)} := by
      ext z
      change 0 < (-1:ℝ) * (z.2 - (t + L (z.1-y))) ↔ z.2 < t + L (z.1-y)
      constructor <;> intro hz <;> linarith
    rwa [he] at hh
  · have hh := mo389436_graph_side_cylinder volume hv (mo389436_height_meas hv j l r c d)
      t b 1 (Or.inl rfl) hval hL (hDensity true t b hval hRight)
    have he : {z : Space m × ℝ | 0 < (1:ℝ) * (z.2 - (t + L (z.1-y)))} =
        {z | t + L (z.1-y) < z.2} := by
      ext z
      change 0 < (1:ℝ) * (z.2 - (t + L (z.1-y))) ↔ t + L (z.1-y) < z.2
      rw [one_mul,sub_pos]
    rwa [he] at hh


theorem mo389436_ae_affine_of_lipschitz_pieces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [ν.IsAddHaarMeasure] [IsUnifLocDoublingMeasure ν]
    {h : E → ℝ} (hh : Measurable h)
    (f : ℕ → E → ℝ) (K : ℕ → NNReal) (hf : ∀ n, LipschitzWith (K n) (f n))
    (hCover : ∀ᵐ y ∂ν, ∃ n, h y = f n y) :
    ∀ᵐ y ∂ν, ∃ L : E →L[ℝ] ℝ, mo389436_ApproxAffineAt ν h y L := by
  let S (n : ℕ) := {y | h y = f n y}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    have heq : S n = {x | h x ≤ f n x} ∩ {x | f n x ≤ h x} := by
      ext x
      exact le_antisymm_iff
    rw [heq]
    exact (measurableSet_le hh (hf n).continuous.measurable).inter
      (measurableSet_le (hf n).continuous.measurable hh)
  have hDensity := ae_all_iff.mpr fun n => mo389436_ae_closedBall_density_compl ν (hS n)
  have hDiff := ae_all_iff.mpr (fun n => (hf n).ae_differentiableAt (μ := ν))
  filter_upwards [hDensity, hDiff, hCover] with y hy hdiff ⟨n, hn⟩
  let L := fderiv ℝ (f n) y
  refine ⟨L, ?_⟩
  intro ε hε
  have hlt : ∀ᶠ z in 𝓝 y, ‖f n z - f n y - L (z-y)‖ ≤ (ε/2) * ‖z-y‖ :=
    (hdiff n).hasFDerivAt.isLittleO.bound (by positivity)
  obtain ⟨δ, hδ, hδle⟩ := Metric.mem_nhds_iff.mp hlt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy n hn)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrr
  have hr' : 0 < r := hr
  apply ENNReal.div_le_div_right _ _
  apply measure_mono
  intro z hz
  refine ⟨hz.1, ?_⟩
  intro hzS
  have hnorm : ‖z-y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.1
  have ht := hδle (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hnorm.trans_lt hrr))
  change h z = f n z at hzS
  have hbound : |h z - h y - L (z-y)| ≤ ε/2*r := by
    rw [hzS, hn, ← Real.norm_eq_abs]
    exact ht.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  exact (not_lt_of_ge (show ε*r ≤ |h z-h y-L (z-y)| from hz.2))
    (hbound.trans_lt (by nlinarith [mul_pos hε hr']))

theorem mo389436_cylinders_give_jump {m : ℕ} (e : Space (m+1) ≃L[ℝ] Space m × ℝ)
    (he : MeasurePreserving e volume ((volume : Measure (Space m)).prod volume))
    {u : Space (m+1) → ℝ} {v : Space m × ℝ → ℝ}
    (hv : Measurable v) (heq : u =ᵐ[volume] v ∘ e)
    (y : Space m) (t a b : ℝ) (hab : a ≠ b) (L : Space m →L[ℝ] ℝ)
    (hleft : mo389436_CylinderLimit volume v (y,t) {z | z.2 < t + L (z.1-y)} a)
    (hright : mo389436_CylinderLimit volume v (y,t) {z | t+ L (z.1-y) < z.2} b) :
    e.symm (y,t) ∈ approximateJumpSet u := by
  let x := e.symm (y,t)
  have hx : e x = (y,t) := e.apply_symm_apply _
  let J : Space (m+1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Space m) ℝ - L.comp
      (ContinuousLinearMap.fst ℝ (Space m) ℝ)).comp e.toContinuousLinearMap
  have hJ (z : Space (m+1)) : J (z-x) = (e z).2 - (t + L ((e z).1-y)) := by
    change (e (z-x)).2 - L ((e (z-x)).1) = _
    rw [map_sub, hx]
    change (e z).2 - t - L ((e z).1-y) = _
    ring
  have hJ0 : J ≠ 0 := by
    intro hh
    have h : J (e.symm (0,1)) = 1 := by
      change (e (e.symm (0,1))).2 - L (e (e.symm (0,1))).1 = _
      simp
    rw [hh, ContinuousLinearMap.zero_apply] at h
    exact zero_ne_one h
  let N := (InnerProductSpace.toDual ℝ (Space (m+1))).symm J
  have hN0 : N ≠ 0 := by
    intro hn
    have hh := congrArg (InnerProductSpace.toDual ℝ (Space (m+1))) hn
    simp [N] at hh
    exact hJ0 hh
  let k := ‖N‖⁻¹
  have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr hN0)
  let ν := k • N
  have hν : ‖ν‖ = 1 := by
    rw [show ν = k • N from rfl, norm_smul, Real.norm_of_nonneg hk.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN0)
  have hi (z : Space (m+1)) : inner ℝ (z-x) ν = k * J (z-x) := by
    rw [show ν = k • N from rfl, real_inner_smul_right, real_inner_comm N (z-x)]
    congr 1
    change (InnerProductSpace.toDual ℝ (Space (m+1)) N) (z-x) = J (z-x)
    simp [N]
  have hw : Continuous (fun z : Space m × ℝ => t + L (z.1-y)) :=
    continuous_const.add (L.continuous.comp (continuous_fst.sub continuous_const))
  have hlm : MeasurableSet {z : Space m × ℝ | z.2 < t + L (z.1-y)} :=
    measurableSet_lt measurable_snd hw.measurable
  have hrm : MeasurableSet {z : Space m × ℝ | t + L (z.1-y) < z.2} :=
    measurableSet_lt hw.measurable measurable_snd
  have hsideL : e ⁻¹' {z | z.2 < t + L (z.1-y)} = {z | inner ℝ (z-x) ν < 0} := by
    ext z
    change (e z).2 < t + L ((e z).1-y) ↔ inner ℝ (z-x) ν < 0
    rw [hi, hJ]
    constructor
    · exact fun hz => mul_neg_of_pos_of_neg hk (sub_neg.mpr hz)
    · contrapose!
      exact fun hz => mul_nonneg hk.le (sub_nonneg.mpr hz)
  have hsideR : e ⁻¹' {z | t + L (z.1-y) < z.2} = {z | 0 < inner ℝ (z-x) ν} := by
    ext z
    change t + L ((e z).1-y) < (e z).2 ↔ 0 < inner ℝ (z-x) ν
    rw [hi, hJ, mul_pos_iff_of_pos_left hk, sub_pos]
  have ha := mo389436_cylinder_to_ball e he hv (x := x) hlm a (by simpa only [hx] using hleft)
  have hb := mo389436_cylinder_to_ball e he hv (x := x) hrm b (by simpa only [hx] using hright)
  rw [hsideL] at ha
  rw [hsideR] at hb
  exact ⟨ν,b,a,hν,hab.symm,(mo389436_approx_congr heq _ _ _).mpr hb,
    (mo389436_approx_congr heq _ _ _).mpr ha⟩


theorem mo389436_translation_test_bound {n : ℕ} {u : Space n → ℝ}
    (hu : Integrable u volume) {Du : VectorMeasure (Space n) (Space n)}
    (hWeak : HasFiniteWeakDerivative u Du) (d : Space n) {ψ : Space n → ℝ}
    (hψ : ContDiff ℝ (⊤ : ENat) ψ) (hcψ : HasCompactSupport ψ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {B : Set (Space n)} (hB : MeasurableSet B)
    (hSupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ψ (x - t • d) ≠ 0 → x ∈ B) :
    ‖∫ x, ψ x * (u (x + d) - u x)‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Space n)‖ * ‖d‖ * Du.variation.real B := by
  let _ := hWeak.1
  let P := ContinuousLinearMap.lsmul ℝ ℝ (E := Space n)
  let m := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have hm : IsFiniteMeasure m := ⟨by simp [m, Real.volume_Ioc]⟩
  let g : Space n × ℝ → ℝ := fun w => u w.1 * (fderiv ℝ ψ (w.1 - w.2 • d)) d
  have hDcont := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hcψ.fderiv ℝ).exists_bound_of_continuous hDcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg : Integrable g (volume.prod m) := by
    have hu' := hu.comp_fst m
    have hcont : Continuous (fun w : Space n × ℝ => (fderiv ℝ ψ (w.1 - w.2 • d)) d) :=
      (hDcont.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).clm_apply continuous_const
    have hm : AEStronglyMeasurable g (volume.prod m) :=
      hu'.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    apply (hu'.norm.const_mul (C * ‖d‖)).mono' hm
    filter_upwards with w
    dsimp [g]
    rw [abs_mul, mul_comm (C * ‖d‖)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := ((fderiv ℝ ψ (w.1 - w.2 • d)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    simpa only [Real.norm_eq_abs] using h
  have hLine (x : Space n) : u x * (ψ (x - d) - ψ x) = -(∫ t, g (x,t) ∂m) := by
    let f := fun t : ℝ => ψ (x - t • d)
    have hder (t : ℝ) : HasDerivAt f (-((fderiv ℝ ψ (x - t • d)) d)) t := by
      have hpath : HasDerivAt (fun z : ℝ => x - z • d) (-d) t := by
        change HasDerivAt ((fun _ : ℝ => x) - (fun z : ℝ => z • d)) (-d) t
        simpa only [id, one_smul, zero_sub] using
          (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const d)
      change HasDerivAt (ψ ∘ fun z : ℝ => x - z • d) _ t
      simpa only [map_neg] using
        ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpath)
    have hDf : deriv f = fun t => -((fderiv ℝ ψ (x - t • d)) d) :=
      funext fun t => (hder t).deriv
    have hCont : Continuous (fun t : ℝ => (fderiv ℝ ψ (x - t • d)) d) :=
      (hDcont.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hh := intervalIntegral.integral_deriv_eq_sub
      (a := 0) (b := 1) (fun t _ => (hder t).differentiableAt)
      (by rw [hDf]; exact hCont.neg.intervalIntegrable _ _)
    rw [hDf, intervalIntegral.integral_of_le zero_le_one, integral_neg] at hh
    change -(∫ t, (fderiv ℝ ψ (x - t • d)) d ∂m) = f 1 - f 0 at hh
    simp only [f, one_smul, zero_smul, sub_zero] at hh
    rw [← hh]
    simp only [g, integral_const_mul, mul_neg]
  have hInt : (∫ x, ψ x * (u (x + d) - u x)) =
      -(∫ t, ∫ x, g (x,t) ∂volume ∂m) := by
    have hu₁ : Integrable (fun x => u (x+d)) volume := hu.comp_add_right d
    have hI₁ := hu₁.bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall hψ1)
    have hI₂ := hu.bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall hψ1)
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Space n)))
      (f := fun x => ψ (x - d) * u x) d
    simp only [add_sub_cancel_right] at hshift
    simp_rw [mul_sub]
    rw [integral_sub hI₁ hI₂, hshift]
    have hI₃ : Integrable (fun x => ψ (x - d) * u x) volume :=
      hu.bdd_mul (hψ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => hψ1 (x-d))
    rw [← integral_sub hI₃ hI₂]
    simp_rw [← sub_mul, mul_comm (_ - _), hLine, integral_neg]
    rw [← integral_prod _ hg, ← integral_prod_swap g]
    change -(∫ w, (g ∘ Prod.swap) w ∂m.prod volume) = _
    rw [integral_prod _ hg.swap]
    rfl
  have hBound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ‖∫ x, g (x,t)‖ ≤ ‖P‖ * ‖d‖ * Du.variation.real B := by
    let φ := fun x : Space n => ψ (x - t • d)
    have hφ : ContDiff ℝ (⊤ : ENat) φ := hψ.comp (contDiff_id.sub contDiff_const)
    have hφc : HasCompactSupport φ := by
      apply HasCompactSupport.intro (hcψ.isCompact.image (continuous_id.add
        (continuous_const (y := t • d))))
      intro x hx
      by_contra hn
      apply hx
      exact ⟨x - t • d, subset_tsupport _ hn, sub_add_cancel _ _⟩
    have hGcont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
        (hφ.continuous_fderiv (by simp))
    have hGcpt : HasCompactSupport (gradient φ) :=
      (hφc.fderiv ℝ).comp_left (InnerProductSpace.toDual ℝ (Space n)).symm.map_zero
    obtain ⟨M, hM⟩ := hGcpt.exists_bound_of_continuous hGcont
    have hI : Integrable (fun x => u x • gradient φ x) volume := by
      apply (hu.norm.const_mul M).mono' (hu.aestronglyMeasurable.smul hGcont.aestronglyMeasurable)
      filter_upwards with x
      change ‖u x • gradient φ x‖ ≤ M * ‖u x‖
      rw [norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
    have hPoint (x : Space n) : g (x,t) = innerSL ℝ d (u x • gradient φ x) := by
      have hF := ((hψ.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (t • d))).fderiv
      have hd' : fderiv ℝ φ x d = fderiv ℝ ψ (x - t • d) d := by
        change fderiv ℝ φ x = _ at hF
        rw [hF]
        rfl
      simp only [g, map_smul, smul_eq_mul, innerSL_apply_apply, inner_gradient_right,
        RCLike.conj_to_real, hd']
    simp_rw [hPoint]
    rw [(innerSL ℝ d).integral_comp_comm hI, hWeak.2 φ hφ hφc, map_neg, norm_neg]
    have hφI : Integrable (fun x => ‖φ x‖) Du.variation :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).norm
    have hBInt : Integrable (B.indicator (fun _ => (1 : ℝ))) Du.variation :=
      (integrable_const 1).indicator hB
    have hmeasure : (∫ x, ‖φ x‖ ∂Du.variation) ≤ Du.variation.real B := by
      have hh := integral_mono_ae hφI hBInt (Eventually.of_forall fun x => by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
          exact hψ1 _
        · rw [Set.indicator_of_notMem hx]
          have he : φ x = 0 := by
            by_contra he
            exact hx (hSupp t ⟨ht.1.le, ht.2⟩ x he)
          change ‖φ x‖ ≤ 0
          rw [he, norm_zero])
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at hh
      exact hh
    calc
      ‖(innerSL ℝ d) (Du.integral φ P)‖ ≤ ‖d‖ * ‖Du.integral φ P‖ := by
        simpa only [Real.norm_eq_abs, innerSL_apply_apply] using
          abs_real_inner_le_norm d (Du.integral φ P)
      _ ≤ ‖d‖ * (‖P‖ * Du.variation.real B) :=
        mul_le_mul_of_nonneg_left
          (VectorMeasure.norm_integral_le_integral_norm.trans
            (mul_le_mul_of_nonneg_left hmeasure (norm_nonneg P))) (norm_nonneg _)
      _ = _ := by ring
  rw [hInt, norm_neg]
  apply (norm_integral_le_integral_norm _).trans
  have hgm := hg.swap.integral_prod_left
  have hConst : Integrable (fun _ : ℝ => ‖P‖ * ‖d‖ * Du.variation.real B) m :=
    integrable_const _
  have hb : ∀ᵐ t ∂m, ‖∫ x, g (x,t)‖ ≤ ‖P‖ * ‖d‖ * Du.variation.real B := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall hBound
  have hle := integral_mono_ae hgm.norm hConst hb
  simpa only [Function.comp_apply, Prod.swap_prod_mk, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, smul_eq_mul, one_mul, m, P] using hle


theorem mo389436_translation_l1_bound {n : ℕ} {u : Space n → ℝ}
    (hu : Integrable u volume) (hmu : Measurable u)
    {Du : VectorMeasure (Space n) (Space n)} (hWeak : HasFiniteWeakDerivative u Du)
    (d : Space n) {C B : Set (Space n)} (hC : IsOpen C) (hB : MeasurableSet B)
    (hIncl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ C, x + t • d ∈ B) :
    (∫ x in C, |u (x+d) - u x|) ≤
      2 * (‖ContinuousLinearMap.lsmul ℝ ℝ (E := Space n)‖ * ‖d‖ * Du.variation.real B) := by
  let f := fun x => u (x+d) - u x
  let M := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Space n)‖ * ‖d‖ * Du.variation.real B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : Integrable f volume := (hu.comp_add_right d).sub hu
  have hF : Measurable f := (hmu.comp (measurable_id.add measurable_const)).sub hmu
  have hK (K : Set (Space n)) (hK : IsCompact K) (hKC : K ⊆ C) :
      ‖∫ x in K, f x‖ ≤ M := by
    obtain ⟨g, D, hD, hGD, hg, hgc, hg01, hlim⟩ := mo389436_smooth_indicator K hK
    obtain ⟨χ, hχ, hχ01, hχsupp, hχK⟩ := exists_contMDiff_support_eq_eq_one_iff
      (n := (⊤ : ENat)) (𝓘(ℝ, Space n)) hC hK.isClosed hKC
    let ψ (k : ℕ) (x : Space n) := g k x * χ x
    have hψ (k : ℕ) : ContDiff ℝ (⊤ : ENat) (ψ k) := (hg k).mul hχ.contDiff
    have hψc (k : ℕ) : HasCompactSupport (ψ k) := by
      apply HasCompactSupport.intro (hgc k).isCompact
      intro x hx
      have hzero : g k x = 0 := by
        by_contra hn
        exact hx (subset_tsupport _ hn)
      change g k x * χ x = 0
      rw [hzero,zero_mul]
    have hψ1 (k : ℕ) (x : Space n) : ‖ψ k x‖ ≤ 1 := by
      have h := hχ01 (Set.mem_range_self x)
      rw [show ψ k x = g k x * χ x from rfl, norm_mul]
      have h₁ : ‖g k x‖ ≤ 1 := by simpa only [Real.norm_of_nonneg (hg01 k x).1] using (hg01 k x).2
      have h₂ : ‖χ x‖ ≤ 1 := by simpa only [Real.norm_of_nonneg h.1] using h.2
      simpa only [mul_one] using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one
    have hBound (k : ℕ) : ‖∫ x, ψ k x * f x‖ ≤ M := by
      apply mo389436_translation_test_bound hu hWeak d (hψ k) (hψc k) (hψ1 k) hB
      intro t ht x hx
      have hxχ : χ (x - t • d) ≠ 0 := right_ne_zero_of_mul hx
      have hxC : x - t • d ∈ C := by rw [← hχsupp]; exact hxχ
      simpa only [sub_add_cancel] using hIncl t ht _ hxC
    have hLim : Tendsto (fun k => ∫ x, ψ k x * f x) atTop (𝓝 (∫ x in K, f x)) := by
      rw [← integral_indicator hK.measurableSet]
      apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      · intro k
        exact (hψ k).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
      · exact hf.norm
      · intro k
        exact Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 k x)
      · filter_upwards with x
        have h := ((hlim x).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => χ x) atTop (𝓝 (χ x)))).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
        by_cases hx : x ∈ K
        · simpa only [ψ, Set.indicator_of_mem hx, (hχK x).mp hx, mul_one, one_mul] using h
        · simpa only [ψ, Set.indicator_of_notMem hx, zero_mul] using h
    exact le_of_tendsto hLim.norm (Eventually.of_forall hBound)
  let ρ : Measure (Space n) := (volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal |f x|)
  have hρ (A : Set (Space n)) (hA : MeasurableSet A) :
      ρ A = ENNReal.ofReal (∫ x in A, |f x|) := by
    rw [withDensity_apply _ hA,
      ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)]
  haveI : IsFiniteMeasure ρ := ⟨by rw [hρ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hRect (S : Set (Space n)) (hS : MeasurableSet S) (hSC : S ⊆ C)
      (hsign : (∀ x ∈ S, 0 ≤ f x) ∨ (∀ x ∈ S, f x ≤ 0)) :
      (∫ x in S, |f x|) ≤ M := by
    have hSmall : ∀ K ⊆ S, IsCompact K → ρ K ≤ ENNReal.ofReal M := by
      intro K hKS hc
      rw [hρ K hc.measurableSet]
      apply ENNReal.ofReal_le_ofReal
      have hl := hK K hc (hKS.trans hSC)
      rcases hsign with hp | hm
      · have heq : (∫ x in K, |f x|) = ∫ x in K, f x :=
          integral_congr_ae ((ae_restrict_iff' hc.measurableSet).mpr
            (Eventually.of_forall fun x hx => abs_of_nonneg (hp x (hKS hx))))
        rw [heq]
        exact (le_abs_self _).trans hl
      · have heq : (∫ x in K, |f x|) = ∫ x in K, -f x :=
          integral_congr_ae ((ae_restrict_iff' hc.measurableSet).mpr
            (Eventually.of_forall fun x hx => abs_of_nonpos (hm x (hKS hx))))
        rw [heq, integral_neg]
        exact (neg_le_abs _).trans hl
    have hLe : ρ S ≤ ENNReal.ofReal M := by
      rw [hS.measure_eq_iSup_isCompact ρ]
      exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => hSmall K hKS hK
    rw [hρ _ hS] at hLe
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _), ENNReal.toReal_ofReal hM] at h'
  let A := C ∩ {x | 0 ≤ f x}
  have hA : MeasurableSet A := hC.measurableSet.inter (measurableSet_le measurable_const hF)
  have hsub : A ⊆ C := Set.inter_subset_left
  have h₁ := hRect A hA hsub (Or.inl fun x hx => hx.2)
  have h₂ := hRect (C \ A) (hC.measurableSet.diff hA) Set.sdiff_subset
    (Or.inr fun x hx => le_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩))
  have hAdd : (∫ x in A, |f x|) + (∫ x in C \ A, |f x|) = ∫ x in C, |f x| := by
    rw [← setIntegral_union Set.disjoint_sdiff_right (hC.measurableSet.diff hA)
      hf.abs.integrableOn hf.abs.integrableOn, Set.union_sdiff_cancel hsub]
  change (∫ x in C, |f x|) ≤ 2 * M
  rw [← hAdd]
  linarith


theorem mo389436_lipschitz_pieces_of_averages {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure E) (h : E → ℝ) (A : E → ℝ → ℝ)
    (hLocal : ∀ᵐ y ∂ν, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      Tendsto (A y) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (h y)) ∧
      ∀ r > 0, r < δ →
        |A y (r/2) - A y r| ≤ M*r ∧
        ∀ z, dist z y ≤ r → |A z r - A y r| ≤ M*r) :
    ∃ (f : ℕ → E → ℝ) (K : ℕ → NNReal), (∀ n, LipschitzWith (K n) (f n)) ∧
      ∀ᵐ y ∂ν, ∃ n, h y = f n y := by
  let c (n : ℕ) : ℝ := (n : ℝ) + 1
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  let S (n : ℕ) : Set E := {y |
    |h y| ≤ c n ∧ Tendsto (A y) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (h y)) ∧
    ∀ r > 0, r < (c n)⁻¹ →
      |A y (r/2) - A y r| ≤ c n*r ∧ ∀ z, dist z y ≤ r → |A z r - A y r| ≤ c n*r}
  have hCover : ∀ᵐ y ∂ν, ∃ n, y ∈ S n := by
    filter_upwards [hLocal] with y ⟨M,δ,hM,hδ,hT,hEst⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max |h y| (max M δ⁻¹))
    have hcn : (n : ℝ) ≤ c n := by dsimp [c]; linarith
    have hh := (le_max_left |h y| (max M δ⁻¹)).trans (hn.le.trans hcn)
    have hmc := (le_max_left M δ⁻¹).trans ((le_max_right |h y| _).trans (hn.le.trans hcn))
    have hdc := (le_max_right M δ⁻¹).trans ((le_max_right |h y| _).trans (hn.le.trans hcn))
    have hsmall : (c n)⁻¹ ≤ δ := by
      exact (inv_le_comm₀ (hc n) hδ).mpr hdc
    refine ⟨n,hh,hT,?_⟩
    intro r hr hrδ
    have hh := hEst r hr (hrδ.trans_le hsmall)
    have hmul := mul_le_mul_of_nonneg_right hmc hr.le
    exact ⟨hh.1.trans hmul, fun z hz => (hh.2 z hz).trans hmul⟩
  have hErr (n : ℕ) {y : E} (hy : y ∈ S n) {r : ℝ} (hr : 0 < r) (hrδ : r < (c n)⁻¹) :
      |h y - A y r| ≤ 2 * c n * r := by
    let s (j : ℕ) := r * (1/2 : ℝ)^j
    have hs (j : ℕ) : 0 < s j := by dsimp [s]; positivity
    have hsr (j : ℕ) : s j ≤ r := by
      dsimp [s]
      exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hsSucc (j : ℕ) : s (j+1) = s j / 2 := by simp only [s, pow_succ]; ring
    have hBound (j : ℕ) : |A y (s j) - A y r| ≤ 2 * c n * (r - s j) := by
      induction j with
      | zero => simp [s]
      | succ j ih =>
        have hh := (hy.2.2 (s j) (hs j) ((hsr j).trans_lt hrδ)).1
        rw [← hsSucc j] at hh
        exact (abs_sub_le (A y (s (j+1))) (A y (s j)) (A y r)).trans
          ((add_le_add hh ih).trans_eq (by rw [hsSucc]; ring))
    have hT : Tendsto s atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs⟩
      simpa only [s,mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).const_mul r
    have hT' := ((hy.2.1.comp hT).sub_const (A y r)).abs
    apply le_of_tendsto hT'
    exact Eventually.of_forall fun j => (hBound j).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (hs j).le) (by positivity))
  let K (n : ℕ) : NNReal := ⟨5 * c n + 2 * (c n)^2, by positivity⟩
  have hLip (n : ℕ) : LipschitzOnWith (K n) h (S n) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    let r := dist x y
    have hr : 0 ≤ r := dist_nonneg
    by_cases h0 : r = 0
    · have hxy : x = y := dist_eq_zero.mp h0
      subst y
      simp
    have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    change |h x - h y| ≤ (K n : ℝ) * r
    by_cases hsmall : r < (c n)⁻¹
    · have h₁ := hErr n hx hp hsmall
      have h₂ := hErr n hy hp hsmall
      have h₃ := (hy.2.2 r hp hsmall).2 x le_rfl
      have ht₁ := abs_sub_le (h x) (A x r) (h y)
      have ht₂ := abs_sub_le (A x r) (A y r) (h y)
      rw [abs_sub_comm (A y r) (h y)] at ht₂
      change |h x - h y| ≤ (5 * c n + 2 * (c n)^2) * r
      nlinarith [mul_nonneg (sq_nonneg (c n)) hr]
    · have hbig := (div_le_iff₀ (hc n)).mp
        (show 1 / c n ≤ r by rw [one_div]; exact le_of_not_gt hsmall)
      have hh := abs_sub (h x) (h y)
      have ht := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 2*c n by positivity)
      change |h x - h y| ≤ (5 * c n + 2 * (c n)^2) * r
      nlinarith [hx.1, hy.1, mul_nonneg (hc n).le hr]
  choose f hf heq using fun n => (hLip n).extend_real
  exact ⟨f,K,hf,hCover.mono fun y ⟨n,hn⟩ => ⟨n,heq n hn⟩⟩


theorem mo389436_integrableOn_ball_of_bounded {m : ℕ} {h : Space m → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) (y : Space m) (r : ℝ) :
    IntegrableOn h (Metric.closedBall y r) volume := by
  let I := Metric.closedBall y r
  let _ : IsFiniteMeasure ((volume : Measure (Space m)).restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; apply IsCompact.measure_lt_top; exact isCompact_closedBall _ _⟩
  exact (integrable_const M).mono' hh.aestronglyMeasurable (Eventually.of_forall hM)

theorem mo389436_real_ball_scaling {m : ℕ} [Nonempty (Fin m)] (x y : Space m)
    {r a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure (Space m)).real (Metric.closedBall x (a*r)) =
      a^m * (volume : Measure (Space m)).real (Metric.closedBall y r) := by
  simp only [Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    ENNReal.ofReal_mul ha, mul_pow, mul_assoc]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]

theorem mo389436_average_step_bound {m : ℕ} [Nonempty (Fin m)]
    {h : Space m → ℝ} (hh : Measurable h) {H : ℝ} (hH : ∀ x, ‖h x‖ ≤ H)
    (τm : Measure (Space m)) [IsFiniteMeasure τm]
    {C : ℝ} (hC : 0 ≤ C)
    (hTr : ∀ (y : Space m) (r : ℝ), 0 < r → ∀ d : Space m,
      (∫ x in Metric.closedBall y r, |h (x+d) - h x|) ≤
        C * ‖d‖ * τm.real (Metric.closedBall y (2*r + ‖d‖)))
    (y : Space m) {r : ℝ} (hr : 0 < r) :
    |(⨍ z in Metric.closedBall y (r/2), h z) - (⨍ z in Metric.closedBall y r, h z)| ≤
      (2 * (4:ℝ)^m * C * r) *
        (τm.real (Metric.closedBall y (4*r)) / (volume : Measure (Space m)).real (Metric.closedBall y r)) := by
  let B := Metric.closedBall y r
  let Cs := Metric.closedBall y (r/2)
  let A := Metric.closedBall (0 : Space m) (2*r)
  let ν : Measure (Space m) := volume
  let μ := ν.restrict B
  let ρ := ν.restrict Cs
  let τ := ν.restrict A
  let vr := ν.real B
  let vs := ν.real Cs
  let va := ν.real A
  have hr0 : 0 < vr := by
    apply ENNReal.toReal_pos _ ((show IsCompact (Metric.closedBall y _) from isCompact_closedBall _ _).measure_lt_top.ne)
    exact (ne_of_gt ((Metric.isOpen_ball.measure_pos ν ⟨y, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)))
  have hs0 : 0 < vs := by
    apply ENNReal.toReal_pos _ ((show IsCompact (Metric.closedBall y _) from isCompact_closedBall _ _).measure_lt_top.ne)
    exact (ne_of_gt ((Metric.isOpen_ball.measure_pos ν ⟨y, Metric.mem_ball_self (by positivity)⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)))
  let _ : IsFiniteMeasure μ := ⟨by
    change (ν.restrict B) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall y r).measure_lt_top⟩
  let _ : IsFiniteMeasure ρ := ⟨by
    change (ν.restrict Cs) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall y (r/2)).measure_lt_top⟩
  let _ : IsFiniteMeasure τ := ⟨by
    change (ν.restrict A) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Space m) (2*r)).measure_lt_top⟩
  have hiμ : Integrable h μ := mo389436_integrableOn_ball_of_bounded hh hH y r
  have hiρ : Integrable h ρ := mo389436_integrableOn_ball_of_bounded hh hH y (r/2)
  let diff : Space m × Space m → ℝ := fun w => h w.2 - h w.1
  have hdiff : Integrable diff (μ.prod ρ) :=
    (hiρ.comp_fst μ).swap.sub (hiμ.comp_fst ρ)
  have heq : (∫ w, diff w ∂μ.prod ρ) =
      (vr*vs) * ((⨍ z in Cs, h z ∂ν) - (⨍ z in B, h z ∂ν)) := by
    rw [integral_prod _ hdiff]
    have hinner (x : Space m) : (∫ z, diff (x,z) ∂ρ) = (∫ z, h z ∂ρ) - vs * h x := by
      change (∫ z, h z - h x ∂ρ) = _
      rw [integral_sub hiρ (integrable_const _), integral_const, smul_eq_mul]
      simp only [ρ,vs,Measure.real,Measure.restrict_apply_univ]
    simp_rw [hinner]
    rw [integral_sub (integrable_const _) (hiμ.const_mul vs), integral_const, integral_const_mul,
      smul_eq_mul]
    rw [show μ.real Set.univ = vr by simp only [μ,vr,Measure.real,Measure.restrict_apply_univ]]
    rw [average_eq, average_eq]
    simp only [Measure.real, smul_eq_mul, Measure.restrict_apply_univ]
    change _ = (vr*vs) * (vs⁻¹ * (∫ z, h z ∂ρ) - vr⁻¹ * (∫ z, h z ∂μ))
    field_simp [hr0.ne',hs0.ne'] <;> ring
  have hBoundPair : (∫ w, |diff w| ∂μ.prod ρ) ≤
      va * (2*r*C*τm.real (Metric.closedBall y (4*r))) := by
    let j : Space m × Space m → ℝ := fun w => |h (w.1+w.2) - h w.1|
    have hj : Integrable j (μ.prod τ) := by
      have hjm : Measurable j := ((hh.comp (measurable_fst.add measurable_snd)).sub
        (hh.comp measurable_fst)).abs
      apply (integrable_const (2*H)).mono' hjm.aestronglyMeasurable
      filter_upwards with w
      dsimp [j]
      rw [abs_abs]
      exact (abs_sub _ _).trans ((add_le_add
        (by simpa only [Real.norm_eq_abs] using hH (w.1+w.2))
        (by simpa only [Real.norm_eq_abs] using hH w.1)).trans_eq (by ring))
    have hshift (x : Space m) (hx : x ∈ B) :
        (∫ z, |diff (x,z)| ∂ρ) ≤ ∫ d, j (x,d) ∂τ := by
      rw [show (∫ z, |diff (x,z)| ∂ρ) = ∫ z in Cs, |diff (x,z)| from rfl,
        ← integral_indicator measurableSet_closedBall]
      rw [← integral_add_left_eq_self (Cs.indicator (fun z => |diff (x,z)|)) x]
      rw [show (∫ d, j (x,d) ∂τ) = ∫ d in A, j (x,d) from rfl,
        ← integral_indicator measurableSet_closedBall]
      have hJi : IntegrableOn (fun d => j (x,d)) A ν := by
        have hm : Measurable (fun d => j (x,d)) :=
          ((hh.comp (show Measurable (fun d : Space m => x+d) from measurable_const.add measurable_id)).sub
            (measurable_const (a := h x))).abs
        apply (integrable_const (2*H) (μ := τ)).mono' hm.aestronglyMeasurable
        filter_upwards with d
        dsimp [j]
        rw [abs_abs]
        exact (abs_sub _ _).trans ((add_le_add
          (by simpa only [Real.norm_eq_abs] using hH (x+d))
          (by simpa only [Real.norm_eq_abs] using hH x)).trans_eq (by ring))
      have hFi : IntegrableOn (fun z => |diff (x,z)|) Cs ν :=
        (hiρ.sub (integrable_const (h x))).abs
      apply integral_mono_ae
        (by simpa only [add_comm x] using (hFi.integrable_indicator measurableSet_closedBall).comp_add_right x)
        (hJi.integrable_indicator measurableSet_closedBall)
      filter_upwards with d
      by_cases hd : x+d ∈ Cs
      · have hdA : d ∈ A := by
          have h1 : dist (x+d) y ≤ r/2 := hd
          have h2 : dist y x ≤ r := by simpa only [B,Metric.mem_closedBall,dist_comm] using hx
          have h3 := (dist_triangle (x+d) y x).trans (add_le_add h1 h2)
          have h4 : dist (x+d) x = ‖d‖ := by rw [dist_eq_norm, add_sub_cancel_left]
          rw [h4] at h3
          change dist d 0 ≤ 2*r
          rw [dist_zero_right]
          linarith
        rw [Set.indicator_of_mem hd, Set.indicator_of_mem hdA]
      · rw [Set.indicator_of_notMem hd]
        exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    rw [integral_prod _ hdiff.abs]
    refine (integral_mono_ae hdiff.abs.integral_prod_left hj.integral_prod_left
      ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall hshift))).trans ?_
    have hswap := integral_prod_swap j (μ := μ) (ν := τ)
    change (∫ z, (j ∘ Prod.swap) z ∂τ.prod μ) = _ at hswap
    rw [integral_prod _ hj.swap, integral_prod _ hj] at hswap
    rw [← hswap]
    apply (integral_mono_ae hj.swap.integral_prod_left (integrable_const (2*r*C*τm.real (Metric.closedBall y (4*r))))
      ((ae_restrict_iff' measurableSet_closedBall).mpr ?_)).trans_eq
    · rw [integral_const, smul_eq_mul]
      simp only [τ,va,Measure.real,Measure.restrict_apply_univ]
    · refine Eventually.of_forall fun d hd => ?_
      have hdn : ‖d‖ ≤ 2*r := by simpa only [A,Metric.mem_closedBall,dist_zero_right] using hd
      have hB : τm.real (Metric.closedBall y (2*r+‖d‖)) ≤ τm.real (Metric.closedBall y (4*r)) :=
        measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
      change (∫ x in B, |h (x+d) - h x|) ≤ _
      refine (hTr y r hr d).trans ?_
      have hm := mul_le_mul
        (mul_le_mul_of_nonneg_left hdn hC) hB ENNReal.toReal_nonneg (by positivity)
      calc
        _ ≤ C*(2*r)*τm.real (Metric.closedBall y (4*r)) := hm
        _ = _ := by ring
  have hAbs := norm_integral_le_integral_norm diff (μ := μ.prod ρ)
  rw [heq] at hAbs
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr0, abs_of_pos hs0] at hAbs
  have hVa : va = 4^m * vs := by
    have hh := mo389436_real_ball_scaling (0 : Space m) y (r := r/2) (a := 4) (by norm_num)
    rwa [show (4:ℝ)*(r/2)=2*r by ring] at hh
  rw [hVa] at hBoundPair
  have hm := hAbs.trans hBoundPair
  change _ ≤ (2 * (4:ℝ)^m * C * r) * (τm.real (Metric.closedBall y (4*r)) / vr)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hr0).2
  have hm' : vr * |(⨍ z in Cs, h z ∂ν) - (⨍ z in B, h z ∂ν)| ≤
      (4:ℝ)^m * (2*r*C*τm.real (Metric.closedBall y (4*r))) := by
    apply le_of_mul_le_mul_right _ hs0
    simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hm
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hm'


theorem mo389436_average_translate_bound {m : ℕ} [Nonempty (Fin m)]
    {h : Space m → ℝ} (hh : Measurable h) {H : ℝ} (hH : ∀ x, ‖h x‖ ≤ H)
    (τm : Measure (Space m)) [IsFiniteMeasure τm]
    {C : ℝ} (hC : 0 ≤ C)
    (hTr : ∀ (y : Space m) (r : ℝ), 0 < r → ∀ d : Space m,
      (∫ x in Metric.closedBall y r, |h (x+d) - h x|) ≤
        C * ‖d‖ * τm.real (Metric.closedBall y (2*r + ‖d‖)))
    {y z : Space m} {r : ℝ} (hr : 0 < r) (hz : dist z y ≤ r) :
    |(⨍ x in Metric.closedBall z r, h x) - (⨍ x in Metric.closedBall y r, h x)| ≤
      C * r * (τm.real (Metric.closedBall y (4*r)) / (volume : Measure (Space m)).real (Metric.closedBall y r)) := by
  let d := z - y
  let B := Metric.closedBall y r
  let Bz := Metric.closedBall z r
  let ν : Measure (Space m) := volume
  let V := ν.real B
  have hD : ‖d‖ ≤ r := by simpa only [d,dist_eq_norm] using hz
  have hv : ν.real Bz = V := by
    simpa only [one_mul, one_pow, V, Bz, B, ν] using
      (mo389436_real_ball_scaling z y (r := r) zero_le_one)
  have heq : (∫ x in Bz, h x) = ∫ x in B, h (x+d) := by
    rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
      ← integral_add_right_eq_self (Bz.indicator h) d]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hmem : x + d ∈ Bz ↔ x ∈ B := by
      change dist (x+(z-y)) z ≤ r ↔ dist x y ≤ r
      rw [dist_eq_norm, dist_eq_norm, show x+(z-y)-z=x-y by abel]
    change Bz.indicator h (x+d) = B.indicator (fun x => h (x+d)) x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hz => hx (hmem.mp hz))]
  have hi := mo389436_integrableOn_ball_of_bounded hh hH y r
  have hj : IntegrableOn (fun x => h (x+d)) B volume :=
    mo389436_integrableOn_ball_of_bounded (hh.comp (measurable_id.add measurable_const))
      (fun x => hH (x+d)) y r
  rw [average_eq, average_eq]
  simp only [Measure.real, smul_eq_mul]
  change |(ν.restrict Bz Set.univ).toReal⁻¹ * (∫ x in Bz, h x) -
    (ν.restrict B Set.univ).toReal⁻¹ * (∫ x in B, h x)| ≤ _
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  change |(ν.real Bz)⁻¹ * (∫ x in Bz, h x) - V⁻¹ * (∫ x in B, h x)| ≤ _
  rw [hv, heq, ← mul_sub, ← integral_sub hj hi, abs_mul, abs_of_nonneg (by positivity)]
  have hA := norm_integral_le_integral_norm ((fun x => h (x+d)) - h) (μ := ν.restrict B)
  have hA' : |∫ x in B, h (x+d)-h x| ≤ ∫ x in B, |h (x+d)-h x| := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hA
  have hMass : τm.real (Metric.closedBall y (2*r + ‖d‖)) ≤ τm.real (Metric.closedBall y (4*r)) :=
    measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hm : C * ‖d‖ * τm.real (Metric.closedBall y (2*r + ‖d‖)) ≤
      C * r * τm.real (Metric.closedBall y (4*r)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hD hC) hMass ENNReal.toReal_nonneg (by positivity)
  calc
    _ ≤ V⁻¹ * (C * r * τm.real (Metric.closedBall y (4*r))) :=
      mul_le_mul_of_nonneg_left (hA'.trans ((hTr y r hr d).trans hm)) (by positivity)
    _ = _ := by
      change V⁻¹*(C*r*τm.real (Metric.closedBall y (4*r))) =
        C*r*(τm.real (Metric.closedBall y (4*r))/V)
      rw [div_eq_mul_inv]
      ring

theorem mo389436_affine_of_translation {m : ℕ}
    {h : Space m → ℝ} (hh : Measurable h) {H : ℝ} (hH : ∀ x, ‖h x‖ ≤ H)
    (τm : Measure (Space m)) [IsFiniteMeasure τm]
    {C : ℝ} (hC : 0 ≤ C)
    (hTr : ∀ (y : Space m) (r : ℝ), 0 < r → ∀ d : Space m,
      (∫ x in Metric.closedBall y r, |h (x+d) - h x|) ≤
        C * ‖d‖ * τm.real (Metric.closedBall y (2*r + ‖d‖))) :
    ∀ᵐ y ∂volume, ∃ L : Space m →L[ℝ] ℝ, mo389436_ApproxAffineAt volume h y L := by
  cases m with
  | zero =>
    filter_upwards with y
    refine ⟨0, ?_⟩
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have he : {z : Space 0 | ε*r ≤ |h z - h y - (0 : Space 0 →L[ℝ] ℝ) (z-y)|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z
      have hz : z=y := Subsingleton.elim _ _
      subst z
      simp [not_le_of_gt (mul_pos hε hr')]
    change 0 = (volume : Measure (Space 0)) (Metric.closedBall y r ∩
      {z | ε*r ≤ |h z - h y - (0 : Space 0 →L[ℝ] ℝ) (z-y)|}) /
      volume (Metric.closedBall y r)
    simp only [he, Set.inter_empty, measure_empty, ENNReal.zero_div]
  | succ m =>
    let ν : Measure (Space (m+1)) := volume
    let V := IsUnifLocDoublingMeasure.vitaliFamily ν 1
    let A (y : Space (m+1)) (r : ℝ) := ⨍ x in Metric.closedBall y r, h x ∂ν
    have hInt : LocallyIntegrable h ν := by
      rw [locallyIntegrable_iff]
      intro K hK
      let _ : IsFiniteMeasure (ν.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact (integrable_const H).mono' hh.aestronglyMeasurable (Eventually.of_forall hH)
    have hLocal : ∀ᵐ y ∂ν, ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
        Tendsto (A y) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (h y)) ∧
        ∀ r > 0, r < δ →
          |A y (r/2) - A y r| ≤ M*r ∧ ∀ z, dist z y ≤ r → |A z r - A y r| ≤ M*r := by
      filter_upwards [V.ae_tendsto_average hInt, V.ae_tendsto_rnDeriv τm, τm.rnDeriv_ne_top ν]
        with y hy hRatio hTop
      have hB : Tendsto (fun r : ℝ => Metric.closedBall y r) (𝓝[Set.Ioi (0 : ℝ)] 0)
          (V.filterAt y) := by
        refine IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt ν
          (K := 1) (fun _ : ℝ => y) id tendsto_id ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [id_eq, one_mul, Metric.mem_closedBall, dist_self]
        exact (show 0 < r from hr).le
      let D := (τm.rnDeriv ν y).toReal + 1
      have hD : 0 < D := by dsimp [D]; positivity
      have hT := (ENNReal.tendsto_toReal hTop).comp (hRatio.comp hB)
      have hM := hT.eventually (gt_mem_nhds (show (τm.rnDeriv ν y).toReal < D by dsimp [D]; linarith))
      rw [eventually_nhdsWithin_iff] at hM
      obtain ⟨δ, hδ, hBound⟩ := Metric.mem_nhds_iff.mp hM
      let P := (4 : ℝ)^(m+1)
      have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
      have hCond (r : ℝ) (hr : 0 < r) (hR : r < δ/4) :
          τm.real (Metric.closedBall y (4*r)) / ν.real (Metric.closedBall y r) ≤ D*P := by
        have hδr : 4*r ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          linarith
        have hr4 : 0 < 4*r := by positivity
        have hb := hBound hδr (show (4*r) ∈ Set.Ioi (0 : ℝ) from hr4)
        change ((τm (Metric.closedBall y (4*r))) / ν (Metric.closedBall y (4*r))).toReal < D at hb
        rw [ENNReal.toReal_div] at hb
        have hscale : ν.real (Metric.closedBall y (4*r)) = P * ν.real (Metric.closedBall y r) :=
          mo389436_real_ball_scaling _ _ (by norm_num)
        change τm.real (Metric.closedBall y (4*r)) / ν.real (Metric.closedBall y (4*r)) < D at hb
        rw [hscale] at hb
        have hp : 0 < ν.real (Metric.closedBall y r) := by
          apply ENNReal.toReal_pos _ ((show IsCompact (Metric.closedBall y r) from isCompact_closedBall _ _).measure_lt_top.ne)
          exact (ne_of_gt ((Metric.isOpen_ball.measure_pos ν ⟨y, Metric.mem_ball_self hr⟩).trans_le
            (measure_mono Metric.ball_subset_closedBall)))
        exact (div_le_iff₀ hp).2 (by
          have hh := (div_lt_iff₀ (mul_pos (lt_of_lt_of_le zero_lt_one hP) hp)).1 hb
          linarith)
      let M := 2*P*C*D*P + C*D*P + 1
      have hM0 : 0 < M := by dsimp [M,P]; positivity
      refine ⟨M,δ/4,hM0,by positivity,hy.comp hB,?_⟩
      intro r hr hrδ
      constructor
      · have hb := (mo389436_average_step_bound hh hH τm hC hTr y hr).trans
          (mul_le_mul_of_nonneg_left (hCond r hr hrδ) (by positivity))
        calc
          _ ≤ (2*P*C*r)*(D*P) := hb
          _ = (2*P*C*D*P)*r := by ring
          _ ≤ M*r := mul_le_mul_of_nonneg_right
            (by
              dsimp [M]
              have hp : 0 ≤ C*D*P := by positivity
              linarith) hr.le
      · intro z hz
        have hb := (mo389436_average_translate_bound hh hH τm hC hTr hr hz).trans
          (mul_le_mul_of_nonneg_left (hCond r hr hrδ) (by positivity))
        calc
          _ ≤ (C*r)*(D*P) := hb
          _ = (C*D*P)*r := by ring
          _ ≤ M*r := mul_le_mul_of_nonneg_right
            (by
              dsimp [M]
              have hp : 0 ≤ 2*P*C*D*P := by positivity
              linarith) hr.le
    obtain ⟨f,K,hf,hCover⟩ := mo389436_lipschitz_pieces_of_averages ν h A hLocal
    exact mo389436_ae_affine_of_lipschitz_pieces ν hh f K hf hCover


theorem mo389436_clip_range (a b z : ℝ) : mo389436_clip a b z ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem mo389436_clip_lip (a b x y : ℝ) :
    |mo389436_clip a b x - mo389436_clip a b y| ≤ |(b-a)⁻¹| * |x-y| := by
  let p := (x-a)/(b-a)
  let q := (y-a)/(b-a)
  have clamp (s t : ℝ) :
      |min (1:ℝ) (max 0 s) - min 1 (max 0 t)| ≤ |s-t| := by
    have h₁ : ∀ s t : ℝ, |max 0 s - max 0 t| ≤ |s-t| := by
      intro s t
      rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
      · rw [max_eq_left hs, max_eq_left ht, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left hs, max_eq_right ht, zero_sub, abs_neg, abs_of_nonneg ht,
          abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
        linarith
      · rw [max_eq_right hs, max_eq_left ht, sub_zero, abs_of_nonneg hs,
          abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
        linarith
      · rw [max_eq_right hs, max_eq_right ht]
    have h₂ : ∀ s t : ℝ, |min 1 s - min 1 t| ≤ |s-t| := by
      intro s t
      have hh := h₁ (1-s) (1-t)
      have hc (z : ℝ) : min 1 z = 1-max 0 (1-z) := by
        rcases le_total z 1 with hz | hz
        · rw [min_eq_right hz, max_eq_right (sub_nonneg.mpr hz)]
          ring
        · rw [min_eq_left hz, max_eq_left (sub_nonpos.mpr hz), sub_zero]
      rw [hc s, hc t]
      rw [show 1-max 0 (1-s)-(1-max 0 (1-t)) = -(max 0 (1-s)-max 0 (1-t)) by ring,
        abs_neg]
      convert hh using 1
      rw [show 1-s-(1-t) = -(s-t) by ring, abs_neg]
    exact (h₂ _ _).trans (h₁ _ _)
  have h := clamp p q
  change _ ≤ _
  refine h.trans_eq ?_
  dsimp [p,q]
  rw [show (x-a)/(b-a)-(y-a)/(b-a)=(b-a)⁻¹*(x-y) by rw [div_eq_mul_inv,div_eq_mul_inv]; ring,
    abs_mul]

theorem mo389436_heights_affine {m : ℕ} (e : Space (m+1) ≃L[ℝ] (Space m × ℝ))
    (he : MeasurePreserving e volume ((volume : Measure (Space m)).prod volume))
    {u : Space (m+1) → ℝ} (hu : Integrable u volume)
    {Du : VectorMeasure (Space (m+1)) (Space (m+1))} (hWeak : HasFiniteWeakDerivative u Du)
    {v : Space m × ℝ → ℝ} (hv : Measurable v) (heq : u =ᵐ[volume] v ∘ e)
    (k l r a b : ℚ) :
    ∀ᵐ y ∂volume, ∃ L : Space m →L[ℝ] ℝ,
      mo389436_ApproxAffineAt volume (mo389436_height v k l r a b) y L := by
  let _ := hWeak.1
  let U := v ∘ e
  have hUi : Integrable U volume := hu.congr heq
  have hUm : Measurable U := hv.comp e.continuous.measurable
  have hWeakU : HasFiniteWeakDerivative U Du := by
    refine ⟨hWeak.1, fun φ hφ hc => ?_⟩
    rw [← hWeak.2 φ hφ hc]
    exact integral_congr_ae (heq.symm.mono fun x hx =>
      congrArg (fun c : ℝ => c • gradient φ x) hx)
  let ν : Measure (Space m) := volume
  let μ := ν.prod (volume : Measure ℝ)
  let π := Prod.fst ∘ e
  have hπ : Measurable π := measurable_fst.comp e.continuous.measurable
  let τm := Measure.map π Du.variation
  let _ : IsFiniteMeasure τm := Measure.isFiniteMeasure_map Du.variation π
  let h := mo389436_height v k l r a b
  let I := Set.Icc (l : ℝ) (r : ℝ)
  let τ := (volume : Measure ℝ).restrict I
  let _ : IsFiniteMeasure τ := ⟨by
    change ((volume : Measure ℝ).restrict I) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc (a := (l : ℝ)) (b := (r : ℝ))).measure_lt_top⟩
  let f (z : ℝ) := mo389436_clip a b ((k : ℝ)*z)
  let c := |((b : ℝ)-(a : ℝ))⁻¹| * |(k : ℝ)|
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF (y : Space m) : Integrable (fun t => f (v (y,t))) τ := by
    have hm : Measurable (fun t => f (v (y,t))) :=
      (mo389436_clip_cont _ _).measurable.comp
        (measurable_const.mul (hv.comp (measurable_const.prodMk measurable_id)))
    exact (integrable_const 1).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        have hbo := mo389436_clip_range (a : ℝ) b ((k : ℝ)*v (y,t))
        change ‖mo389436_clip a b ((k : ℝ) * v (y,t))‖ ≤ 1
        exact (Real.norm_of_nonneg hbo.1).trans_le hbo.2)
  have hB (y : Space m) : ‖h y‖ ≤ |(r : ℝ)| + τ.real Set.univ := by
    change |(r : ℝ) - ∫ t, f (v (y,t)) ∂τ| ≤ _
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    have hnorm := norm_integral_le_integral_norm (fun t => f (v (y,t))) (μ := τ)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hB := integral_mono_ae (hF y).norm (integrable_const (1 : ℝ))
      (Eventually.of_forall fun t => by
        have hb := mo389436_clip_range (a : ℝ) b ((k : ℝ)*v (y,t))
        change ‖f (v (y,t))‖ ≤ 1
        exact (Real.norm_of_nonneg hb.1).trans_le hb.2)
    simpa only [integral_const, smul_eq_mul, mul_one] using hB
  let P := ContinuousLinearMap.lsmul ℝ ℝ (E := Space (m+1))
  let C := c * (2 * ‖P‖ * ‖e.symm.toContinuousLinearMap‖)
  apply mo389436_affine_of_translation (mo389436_height_meas hv k l r a b) hB τm
    (show 0 ≤ C by dsimp [C]; positivity)
  intro y ρ hρ d
  let W := Metric.closedBall y ρ
  let D := e.symm (d,0)
  let A := π ⁻¹' Metric.ball y (2*ρ)
  let B := π ⁻¹' Metric.closedBall y (2*ρ + ‖d‖)
  have hA : IsOpen A := Metric.isOpen_ball.preimage (continuous_fst.comp e.continuous)
  have hBm : MeasurableSet B := hπ measurableSet_closedBall
  have hIncl (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Space (m+1)) (hx : x ∈ A) :
      x+s•D ∈ B := by
    have hx' : ‖π x-y‖ < 2*ρ := by
      simpa only [A,Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hx
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    change ‖(e (x+s•D)).1-y‖ ≤ 2*ρ+‖d‖
    rw [map_add,map_smul,show e D = (d,0) from e.apply_symm_apply _]
    change ‖π x+s•d-y‖ ≤ _
    rw [show π x+s•d-y = (π x-y)+s•d by abel]
    refine (norm_add_le _ _).trans (add_le_add hx'.le ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hEstimate := mo389436_translation_l1_bound hUi hUm hWeakU D hA hBm hIncl
  have hD : ‖D‖ ≤ ‖e.symm.toContinuousLinearMap‖*‖d‖ := by
    have hh := e.symm.toContinuousLinearMap.le_opNorm (d,0)
    simpa [D,Prod.norm_def] using hh
  have hvI : Integrable v μ :=
    ((MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he).integrable_comp_of_integrable hUi).congr
      (Eventually.of_forall fun x => by simp [U])
  let diff : Space m × ℝ → ℝ := fun w => |v (w+(d,0)) - v w|
  have hdiff : Integrable diff μ := ((hvI.comp_add_right (d,0)).sub hvI).abs
  have hline : ∀ᵐ z ∂ν, |h (z+d)-h z| ≤ c * ∫ t, diff (z,t) := by
    filter_upwards [hdiff.prod_right_ae] with z hvz
    change |((r : ℝ) - (∫ t, f (v (z+d,t)) ∂τ)) -
      ((r : ℝ) - (∫ t, f (v (z,t)) ∂τ))| ≤ _
    rw [show ∀ x₁ x₂ : ℝ, (r:ℝ)-x₁-((r:ℝ)-x₂) = -(x₁-x₂) by intros; ring,
      abs_neg, ← integral_sub (hF (z+d)) (hF z)]
    have hi := norm_integral_le_integral_norm (fun t => f (v (z+d,t))-f (v (z,t))) (μ := τ)
    rw [Real.norm_eq_abs] at hi
    apply hi.trans
    have hl := integral_mono_ae ((hF (z+d)).sub (hF z)).norm
      ((hvz.const_mul c).integrableOn) (Eventually.of_forall fun t => by
        change ‖f (v (z+d,t)) - f (v (z,t))‖ ≤ c * diff (z,t)
        rw [Real.norm_eq_abs]
        refine (mo389436_clip_lip _ _ _ _).trans_eq ?_
        have hp : (z,t) + (d,0) = (z+d,t) := Prod.ext rfl (add_zero _)
        simp only [diff, hp]
        rw [← mul_sub, abs_mul]; dsimp [c]; ring)
    rw [integral_const_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hvz (Eventually.of_forall fun _ => abs_nonneg _)) hc)
  have hLh := mo389436_height_meas hv k l r a b
  have hLhi : IntegrableOn (fun z => |h (z+d)-h z|) W ν :=
    ((mo389436_integrableOn_ball_of_bounded (hLh.comp (measurable_id.add measurable_const))
      (fun z => hB (z+d)) y ρ).sub (mo389436_integrableOn_ball_of_bounded hLh hB y ρ)).abs
  have hLe := integral_mono_ae hLhi ((hdiff.integral_prod_left.const_mul c).integrableOn)
    (ae_restrict_of_ae hline)
  rw [integral_const_mul] at hLe
  have hRaw : (∫ z in W, ∫ t, diff (z,t) ∂(volume : Measure ℝ) ∂ν) ≤
      2 * ‖P‖ * (‖e.symm.toContinuousLinearMap‖ * ‖d‖) * Du.variation.real B := by
    have hProd : (∫ z in W, ∫ t, diff (z,t) ∂(volume : Measure ℝ) ∂ν) =
        ∫ w in Prod.fst ⁻¹' W, diff w ∂μ := by
      rw [← integral_indicator (s := W) measurableSet_closedBall,
        ← integral_indicator (s := Prod.fst ⁻¹' W) (measurable_fst measurableSet_closedBall)]
      rw [integral_prod _ (hdiff.indicator (measurable_fst measurableSet_closedBall))]
      apply integral_congr_ae
      filter_upwards with z
      change W.indicator (fun z => ∫ t, diff (z,t)) z =
        ∫ t, (Prod.fst ⁻¹' W).indicator diff (z,t)
      by_cases hz : z ∈ W
      · rw [Set.indicator_of_mem hz]
        exact integral_congr_ae (Eventually.of_forall fun t =>
          (Set.indicator_of_mem (show (z,t) ∈ Prod.fst ⁻¹' W from hz) diff).symm)
      · rw [Set.indicator_of_notMem hz]
        have he : (fun t : ℝ => (Prod.fst ⁻¹' W).indicator diff (z,t)) = fun _ => 0 :=
          funext fun t => Set.indicator_of_notMem (show (z,t) ∉ Prod.fst ⁻¹' W from hz) diff
        rw [he, integral_zero]
    rw [hProd]
    have hrr : ρ < 2*ρ := by linarith
    have hsub : (Prod.fst : Space m × ℝ → Space m) ⁻¹' W ⊆
        Prod.fst ⁻¹' Metric.ball y (2*ρ) :=
      Set.preimage_mono (Metric.closedBall_subset_ball hrr)
    have hOpen : MeasurableSet ((Prod.fst : Space m × ℝ → Space m) ⁻¹'
        Metric.ball y (2*ρ)) := measurable_fst Metric.isOpen_ball.measurableSet
    refine (setIntegral_mono_set hdiff.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)).trans ?_
    change (∫ x in (Prod.fst : Space m × ℝ → Space m) ⁻¹' Metric.ball y (2*ρ),
      diff x ∂μ) ≤ _
    rw [← integral_indicator hOpen,
      ← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    have heq : ∀ x, ((Prod.fst ⁻¹' Metric.ball y (2*ρ)).indicator diff) (e x) =
        A.indicator (fun x => |U (x+D)-U x|) x := by
      intro x
      by_cases hx : x ∈ A
      · have hx' : e x ∈ Prod.fst ⁻¹' Metric.ball y (2*ρ) := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        simp only [U,diff,Function.comp_apply,map_add,e.apply_symm_apply,D]
      · have hx' : e x ∉ Prod.fst ⁻¹' Metric.ball y (2*ρ) := hx
        rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx']
    simp_rw [heq, integral_indicator hA.measurableSet]
    calc
      _ ≤ 2 * (‖P‖ * ‖D‖ * Du.variation.real B) := hEstimate
      _ = 2 * ‖P‖ * ‖D‖ * Du.variation.real B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (by positivity)) ENNReal.toReal_nonneg
  have hb : τm.real (Metric.closedBall y (2*ρ+‖d‖)) = Du.variation.real B := by
    simp only [τm, Measure.real, Measure.map_apply hπ measurableSet_closedBall, B]
  calc
    _ ≤ c * (∫ z in W, ∫ t, diff (z,t) ∂(volume : Measure ℝ) ∂ν) := hLe
    _ ≤ c * (2 * ‖P‖ * (‖e.symm.toContinuousLinearMap‖ * ‖d‖) * Du.variation.real B) :=
      mul_le_mul_of_nonneg_left hRaw hc
    _ = _ := by
      rw [hb]
      dsimp [C]
      ring


theorem OMA.solution : type_of% @OMA.S_mo_389436.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    intro u Du hu hWeak hJump hPrecise p
    have hLift (i : Fin (m + 1)) (v : Space m × ℝ → ℝ) (hv : Measurable v)
        (heq : u =ᵐ[volume] v ∘ mo389436_coordinateSplit m i) :
        ∀ᵐ y ∂volume, ∀ t a b, a ≠ b → mo389436_SliceTraces v y t a b →
          (mo389436_coordinateSplit m i).symm (y,t) ∈ approximateJumpSet u := by
      let e := mo389436_coordinateSplit m i
      have he := mo389436_coordinateSplit_preserving m i
      have hAffine := mo389436_heights_affine e he hu hWeak hv heq
      filter_upwards [mo389436_jump_cylinders hv hAffine] with y hy t a b hab htr
      obtain ⟨L,hL,hR⟩ := hy t a b hab htr
      exact mo389436_cylinders_give_jump e he hv heq y t a b hab L hL hR
    let L (i : Fin (m+1)) : Space (m+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
    let σ (i : Fin (m+1)) := Du.mapRange (L i).toAddMonoidHom (L i).continuous
    have hz (i : Fin (m+1)) : (σ i).variation (u ⁻¹' {p}) = 0 :=
      mo389436_coordinate_locality i hu hWeak hJump hPrecise (hLift i) p
    let T (i : Fin (m+1)) := toMeasurable (σ i).variation (u ⁻¹' {p})
    let A := ⋂ i, T i
    have hA : MeasurableSet A := MeasurableSet.iInter fun i => measurableSet_toMeasurable _ _
    have hsub : u ⁻¹' {p} ⊆ A :=
      fun x hx => Set.mem_iInter.mpr fun i => subset_toMeasurable _ _ hx
    apply measure_mono_null hsub
    apply (VectorMeasure.variation_apply_eq_zero hA).mpr
    intro S hSA hS
    ext i
    have hi : (σ i).variation (T i) = 0 := (measure_toMeasurable _).trans (hz i)
    have hSZ := (VectorMeasure.variation_apply_eq_zero (measurableSet_toMeasurable _ _)).mp hi S
      (hSA.trans (Set.iInter_subset T i)) hS
    change (Du S).ofLp i = 0
    change (Du S).ofLp i = 0 at hSZ
    exact hSZ
