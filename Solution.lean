module

public import Mathlib

/-!
# A measurable image that fails universal measurability

The general closure claim is false. A measurable map from a universally measurable subset of the real line, with its induced Borel measurable structure, can have a range that fails universal measurability.

Mathematical source: https://mathoverflow.net/questions/484931
-/

@[expose] public section

namespace OMA.S_mo_484931

open MeasureTheory

/-- A set of reals is measurable in the completion of every finite Borel measure. -/
def UniversallyMeasurable (s : Set ℝ) : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], NullMeasurableSet s μ

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Set ℝ), (UniversallyMeasurable X →
      ∀ (f : X → ℝ), (Measurable f → UniversallyMeasurable (Set.range f)))

end OMA.S_mo_484931

open MeasureTheory Set Cardinal
open scoped ENNReal

abbrev Mo484931Code := ℕ → ℕ → Bool

lemma mo484931_null_codes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ R : Set (ℝ × Mo484931Code), MeasurableSet R ∧
      (∀ c : Mo484931Code, μ ((fun x : ℝ => (x, c)) ⁻¹' R) = 0) ∧
      (∀ T : Set ℝ, μ T = 0 → ∃ c : Mo484931Code, T ⊆ (fun x : ℝ => (x, c)) ⁻¹' R) := by
  classical
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  obtain ⟨W, hWB, hW⟩ := hB.open_eq_sUnion (u := (univ : Set ℝ)) isOpen_univ
  have hBne : B.Nonempty := by
    obtain ⟨U, hUW, _⟩ := mem_sUnion.mp (hW ▸ (mem_univ (0 : ℝ)))
    exact ⟨U, hWB hUW⟩
  obtain ⟨U, hU⟩ := hBc.exists_surjective hBne
  -- Each row of the code selects basis elements for one open set.
  let R : Set (ℝ × Mo484931Code) :=
    ⋂ n : ℕ, ⋃ k : ℕ, (U k : Set ℝ) ×ˢ {c | c n k = true}
  have hR : MeasurableSet R := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
    have he : Measurable (fun c : Mo484931Code => c n k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply n)
    exact (hB.isOpen (U k).property).measurableSet.prod (he (measurableSet_singleton true))
  let good : Set Mo484931Code := {c | μ ((fun x : ℝ => (x, c)) ⁻¹' R) = 0}
  have hgood : MeasurableSet good :=
    measurable_measure_prodMk_right hR (measurableSet_singleton 0)
  refine ⟨R ∩ Prod.snd ⁻¹' good, hR.inter (measurable_snd hgood), ?_, ?_⟩
  · intro c
    by_cases hc : c ∈ good
    · exact measure_mono_null (fun _ hx => hx.1) hc
    · have hEmpty : (fun x : ℝ => (x, c)) ⁻¹' (R ∩ Prod.snd ⁻¹' good) = ∅ := by
        ext x
        simp [hc]
      rw [hEmpty, measure_empty]
  · intro T hT
    have hVex (n : ℕ) :
        ∃ V ⊇ T, IsOpen V ∧ μ V < ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      apply T.exists_isOpen_lt_of_lt
      rw [hT, ENNReal.ofReal_pos]
      positivity
    choose V hTV hVo hVsmall using hVex
    choose S hSB hVS using fun n => hB.open_eq_sUnion (hVo n)
    let c : Mo484931Code := fun n k => decide ((U k : Set ℝ) ∈ S n)
    have hSection : (fun x : ℝ => (x, c)) ⁻¹' R = ⋂ n, V n := by
      ext x
      simp only [mem_preimage, R, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq,
        c, decide_eq_true_eq]
      apply forall_congr'
      intro n
      rw [hVS n, mem_sUnion]
      constructor
      · rintro ⟨k, hx, hk⟩
        exact ⟨U k, hk, hx⟩
      · rintro ⟨A, hA, hx⟩
        obtain ⟨k, hk⟩ := hU ⟨A, hSB n hA⟩
        exact ⟨k, hk ▸ hx, hk ▸ hA⟩
    have hc : c ∈ good := by
      change μ ((fun x : ℝ => (x, c)) ⁻¹' R) = 0
      rw [hSection]
      by_contra hn
      have hp : 0 < (μ (⋂ n, V n)).toReal :=
        ENNReal.toReal_pos hn (measure_ne_top μ _)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
      have hle : μ (⋂ n, V n) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
        (measure_mono (iInter_subset V n)).trans_lt (hVsmall n)
      have := ENNReal.toReal_mono (by simp) hle.le
      rw [ENNReal.toReal_ofReal (by positivity)] at this
      exact (not_lt_of_ge this) hn
    refine ⟨c, fun x hx => ⟨?_, hc⟩⟩
    change x ∈ (fun x : ℝ => (x, c)) ⁻¹' R
    rw [hSection]
    exact mem_iInter.mpr fun n => hTV n hx

lemma mo484931_null_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : Set (α × β)} (hR : MeasurableSet R)
    (hprod : (μ.prod ν) R = 0)
    {A : Set α} (hA : μ A ≠ 0) :
    ∃ a ∈ A, ν (Prod.mk a ⁻¹' R) = 0 := by
  have hae : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' R) = 0 := by
    rw [Measure.prod_apply hR] at hprod
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hR)).mp hprod
  by_contra h
  apply hA
  refine measure_mono_null (fun a ha => ?_) (ae_iff.mp hae)
  exact fun ha' => h ⟨a, ha, ha'⟩

open OMA.S_mo_484931

lemma mo484931_exists_nonuniversal : ∃ S : Set ℝ, ¬ UniversallyMeasurable S := by
  classical
  by_contra hn
  push Not at hn
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hμ : μ (univ : Set ℝ) = 1 := by
    norm_num [μ, Measure.restrict_apply_univ, Real.volume_Icc]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  let r : ℝ → ℝ → Prop := WellOrderingRel
  have hwf : WellFounded r := WellOrderingRel.isWellOrder.wf
  -- Cut off the well-order at its first initial segment of positive outer measure.
  let initial (a : ℝ) := {x : ℝ | r x a}
  have hex : ∃ S : Set ℝ, μ S ≠ 0 ∧ ∀ x ∈ S, μ (initial x) = 0 := by
    by_cases h : ({x : ℝ | μ (initial x) ≠ 0} : Set ℝ).Nonempty
    · obtain ⟨a, ha, hmin⟩ := hwf.has_min _ h
      refine ⟨initial a, ha, ?_⟩
      intro x hx
      by_contra hpos
      exact hmin x hpos hx
    · refine ⟨univ, by rw [hμ]; simp, ?_⟩
      intro x _
      by_contra hpos
      exact h ⟨x, hpos⟩
  obtain ⟨S, hS, hinit⟩ := hex
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ r p.1 p.2}
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (ℝ × ℝ)
  let η : Measure ℝ := Measure.map e (μ.prod μ)
  have hpres : MeasurePreserving e (μ.prod μ) η := ⟨he.measurable, rfl⟩
  have hT : NullMeasurableSet T (μ.prod μ) := by
    have hh := (hn (e '' T) η).preimage hpres.quasiMeasurePreserving
    rwa [preimage_image_eq _ he.injective] at hh
  obtain ⟨B, hBT, hB, hBae⟩ := hT.exists_measurable_subset_ae_eq
  have hBzero : (μ.prod μ) B = 0 := by
    rw [Measure.prod_apply_symm hB]
    have hsec (y : ℝ) : μ ((fun x : ℝ => (x, y)) ⁻¹' B) = 0 := by
      by_cases hy : y ∈ S
      · exact measure_mono_null (fun x hx => (hBT hx).2.2) (hinit y hy)
      · have hempty : ((fun x : ℝ => (x, y)) ⁻¹' B) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx => hy (hBT hx).2.1
        rw [hempty, measure_empty]
    simp only [hsec, lintegral_zero]
  have hTzero : (μ.prod μ) T = 0 := (measure_congr hBae).symm.trans hBzero
  obtain ⟨C, hTC, hC, hCzero⟩ := exists_measurable_superset_of_null hTzero
  obtain ⟨a, ha, hslice⟩ := mo484931_null_section μ μ hC hCzero hS
  have hsingle : μ ({a} : Set ℝ) = 0 := measure_singleton a
  apply hS
  refine measure_mono_null (t := Prod.mk a ⁻¹' C ∪ (initial a ∪ {a})) ?_
    (measure_union_null hslice (measure_union_null (hinit a ha) hsingle))
  intro y hy
  rcases trichotomous_of r a y with hay | rfl | hya
  · exact Or.inl (hTC ⟨ha, hy, hay⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl hya)

lemma mo484931_remove_interior (μ : Measure ℝ) [IsFiniteMeasure μ] {A : Set ℝ}
    (hA : ¬ NullMeasurableSet A μ) :
    ∃ S ⊆ A, ¬ NullMeasurableSet S μ ∧
      ∀ T ⊆ S, NullMeasurableSet T μ → μ T = 0 := by
  -- The complement of this hull is a largest measurable subset of A modulo null sets.
  let B := toMeasurable μ Aᶜ
  have hB : MeasurableSet B := measurableSet_toMeasurable μ Aᶜ
  have hAB : Aᶜ ⊆ B := subset_toMeasurable μ Aᶜ
  have hunion : (A ∩ B) ∪ Bᶜ = A := by
    ext x
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · by_contra hn
        exact hx (hAB hn)
    · intro hx
      by_cases h : x ∈ B
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  refine ⟨A ∩ B, inter_subset_left, ?_, ?_⟩
  · intro hn
    apply hA
    rw [← hunion]
    exact hn.union hB.compl.nullMeasurableSet
  · intro T hTS hT
    obtain ⟨K, hKT, hK, hKae⟩ := hT.exists_measurable_subset_ae_eq
    rw [← measure_congr hKae]
    have hKB : K ⊆ B := hKT.trans (hTS.trans inter_subset_right)
    have hmono : μ B ≤ μ (B \ K) := by
      change μ (toMeasurable μ Aᶜ) ≤ μ (B \ K)
      rw [measure_toMeasurable]
      apply measure_mono
      intro x hx
      exact ⟨hAB hx, fun hxK => hx (hTS (hKT hxK)).1⟩
    have hsum : μ (B \ K) + μ K = μ B := by
      rw [measure_sdiff hKB hK.nullMeasurableSet (measure_ne_top μ K)]
      exact tsub_add_cancel_of_le (measure_mono hKB)
    have hfin := measure_ne_top μ (B \ K)
    have hle := ENNReal.toReal_mono hfin hmono
    have heq := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hfin (measure_ne_top μ K)] at heq
    by_contra hn
    have hpos := ENNReal.toReal_pos hn (measure_ne_top μ K)
    linarith

theorem OMA.disproof : ¬ (@OMA.S_mo_484931.claim) := by
  classical
  intro hmain
  let P : Set Cardinal := {κ | ∃ A : Set ℝ, #A = κ ∧ ¬ UniversallyMeasurable A}
  obtain ⟨A₀, hA₀⟩ := mo484931_exists_nonuniversal
  have hP : P.Nonempty := ⟨#A₀, A₀, rfl, hA₀⟩
  obtain ⟨κ, ⟨A, hAcard, hA⟩, hκ⟩ := (wellFounded_lt : WellFounded ((· < ·) : Cardinal → Cardinal → Prop)).has_min P hP
  have hsmall (T : Set ℝ) (hT : #T < κ) : UniversallyMeasurable T := by
    by_contra hn
    exact hκ (#T) ⟨T, rfl, hn⟩ hT
  change ¬ (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], NullMeasurableSet A μ) at hA
  push Not at hA
  obtain ⟨μ, hfin, hAμ⟩ := hA
  let : IsFiniteMeasure μ := hfin
  obtain ⟨S, hSA, hS, hnull⟩ := mo484931_remove_interior μ hAμ
  have hSuniv : ¬ UniversallyMeasurable S := fun h => hS (h μ)
  have hμS : μ S ≠ 0 := fun h => hS (.of_null h)
  have hScard : #S = κ := by
    apply le_antisymm ((Cardinal.mk_le_mk_of_subset hSA).trans_eq hAcard)
    exact le_of_not_gt (fun h => hSuniv (hsmall S h))
  let I := κ.ord.ToType
  have hI : #I = #S := by
    rw [hScard]
    exact (Cardinal.mk_toType _).trans (by simp)
  have hIio (i : I) : #(Iio i) < κ := by
    have hcard : #I = κ := hI.trans hScard
    have hord : (#I).ord = Ordinal.type (fun a b : I => a < b) :=
      (congrArg Cardinal.ord hcard).trans (Ordinal.type_toType κ.ord).symm
    exact (Cardinal.mk_Iio_lt i hord).trans_eq hcard
  let eqv : I ≃ S := Classical.choice (Cardinal.eq.mp hI)
  let x : I → ℝ := fun i => (eqv i).val
  have hx : Function.Injective x := fun _ _ h => eqv.injective (Subtype.ext h)
  have hxS (i : I) : x i ∈ S := (eqv i).property
  have hxs (a : ℝ) (ha : a ∈ S) : ∃ i : I, x i = a := by
    obtain ⟨i, hi⟩ := eqv.surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨R, hR, hRzero, hRcover⟩ := mo484931_null_codes μ
  have hex (i : I) : ∃ c : Mo484931Code, ∀ j ≤ i, (x j, c) ∈ R := by
    let T := x '' Iio i
    have hTcard : #T < κ := by
      rw [Cardinal.mk_image_eq hx]
      exact hIio i
    have hTzero : μ T = 0 :=
      hnull T (by rintro _ ⟨j, _, rfl⟩; exact hxS j) (hsmall T hTcard μ)
    have hz : μ (T ∪ {x i}) = 0 :=
      measure_union_null hTzero
        (hnull _ (singleton_subset_iff.mpr (hxS i)) (measurableSet_singleton _).nullMeasurableSet)
    obtain ⟨c, hc⟩ := hRcover _ hz
    refine ⟨c, fun j hji => hc ?_⟩
    rcases lt_or_eq_of_le hji with hlt | rfl
    · exact Or.inl ⟨j, hlt, rfl⟩
    · exact Or.inr rfl
  choose c hc using hex
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (ℝ × Mo484931Code)
  let g : I → ℝ × Mo484931Code := fun i => (x i, c i)
  have hg : Function.Injective g := fun _ _ h => hx (congrArg Prod.fst h)
  let Y : Set ℝ := range (e ∘ g)
  have hY : UniversallyMeasurable Y := by
    intro ν hν
    let ρ := Measure.comap e ν
    let : IsFiniteMeasure ρ := ⟨by
      change (Measure.comap e ν) univ < ⊤
      rw [he.comap_apply]
      exact measure_lt_top ν _⟩
    let σ := Measure.map Prod.snd ρ
    have hRprod : (μ.prod σ) R = 0 := by
      rw [Measure.prod_apply_symm hR]
      simp only [hRzero, lintegral_zero]
    obtain ⟨a, ha, hsection⟩ := mo484931_null_section μ σ hR hRprod hμS
    obtain ⟨i, hi⟩ := hxs a ha
    -- The initial segment has smaller cardinality and the remaining codes lie in a null section.
    let D : Set ℝ := (e ∘ g) '' Iio i
    have hDcard : #D < κ := by
      rw [Cardinal.mk_image_eq (he.injective.comp hg)]
      exact hIio i
    let N := e '' (Prod.snd ⁻¹' (Prod.mk a ⁻¹' R))
    have hN : ν N = 0 := by
      change ν (e '' (Prod.snd ⁻¹' (Prod.mk a ⁻¹' R))) = 0
      rw [← he.comap_apply, ← Measure.map_apply measurable_snd
        (measurable_prodMk_left hR)]
      exact hsection
    have hYD : Y = D ∪ (Y ∩ N) := by
      apply Subset.antisymm
      · rintro _ ⟨j, rfl⟩
        by_cases hji : j < i
        · exact Or.inl ⟨j, hji, rfl⟩
        · refine Or.inr ⟨⟨j, rfl⟩, g j, ?_, rfl⟩
          change (a, c j) ∈ R
          rw [← hi]
          exact hc j i (le_of_not_gt hji)
      · exact union_subset (image_subset_range _ _) inter_subset_left
    rw [hYD]
    exact (hsmall D hDcard ν).union (.of_null (measure_mono_null inter_subset_right hN))
  let k : Y → ℝ × Mo484931Code := fun y => g (Classical.choose y.property)
  have hk (y : Y) : e (k y) = y.val := Classical.choose_spec y.property
  have hkm : Measurable k := by
    apply he.measurable_comp_iff.mp
    have hcomp : e ∘ k = (Subtype.val : Y → ℝ) := funext hk
    rw [hcomp]
    exact measurable_subtype_coe
  let f : Y → ℝ := Prod.fst ∘ k
  have hfm : Measurable f := measurable_fst.comp hkm
  have hfS : range f = S := by
    apply Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      exact hxS _
    · intro a ha
      obtain ⟨i, rfl⟩ := hxs a ha
      let y : Y := ⟨e (g i), ⟨i, rfl⟩⟩
      have hki : k y = g i := he.injective (hk y)
      exact ⟨y, congrArg Prod.fst hki⟩
  exact hSuniv (hfS ▸ hmain Y hY f hfm)
