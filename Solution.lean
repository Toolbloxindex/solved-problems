module

public import Mathlib

/-!
# Predictability of time integrals

On a finite time interval, a strongly predictable process in a separable real Banach space whose expected norm is uniformly bounded admits a strongly predictable time-integral process. At each fixed time the path is integrable almost surely, and the integral agrees almost surely with the new process.

Mathematical source: https://mathoverflow.net/questions/335313
-/

@[expose] public section

namespace OMA.S_mo_335313

open MeasureTheory
open scoped ENNReal NNReal

universe u v

/-- Lebesgue measure on the closed interval of times from zero through `T`. -/
noncomputable def timeMeasure (T : ℝ≥0) : Measure (Set.Iic T) :=
  (volume : Measure ℝ).comap (fun t : Set.Iic T => ((t : ℝ≥0) : ℝ))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E] (T : ℝ≥0)
      (𝓕 : Filtration (Set.Iic T) ‹MeasurableSpace Ω›) (X : Set.Iic T → Ω → E),
      (IsStronglyPredictable 𝓕 X →
        ((⨆ t : Set.Iic T, ∫⁻ ω, ‖X t ω‖ₑ ∂P) < ∞) →
        ∃ Y : Set.Iic T → Ω → E, IsStronglyPredictable 𝓕 Y ∧
          ∀ t, ∀ᵐ ω ∂P,
            IntegrableOn (fun s => X s ω) (Set.Iic t) (timeMeasure T) ∧
            Y t ω = ∫ s in Set.Iic t, X s ω ∂(timeMeasure T))

end OMA.S_mo_335313

open MeasureTheory Set OMA.S_mo_335313
open scoped ENNReal NNReal

theorem mo335313_predictable_bot {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    [m : MeasurableSpace Ω] (F : Filtration ι m) {A : Set Ω}
    (hA : @MeasurableSet Ω (F ⊥) A) :
    @MeasurableSet (ι × Ω) F.predictable ({⊥} ×ˢ A) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)

theorem mo335313_predictable_above {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    [m : MeasurableSpace Ω] (F : Filtration ι m) (a : ι) {A : Set Ω}
    (hA : @MeasurableSet Ω (F a) A) :
    @MeasurableSet (ι × Ω) F.predictable (Ioi a ×ˢ A) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, A, hA, rfl⟩)

-- The capped time is above a threshold precisely when both time coordinates are above it.
theorem mo335313_measurable_min {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [m : MeasurableSpace Ω]
    (F : Filtration ι m) (hIoi : ∀ a : ι, MeasurableSet (Ioi a)) :
    letI : MeasurableSpace (ι × Ω) := F.predictable
    Measurable (fun p : (ι × Ω) × ι => (min p.1.1 p.2, p.1.2)) := by
  letI : MeasurableSpace (ι × Ω) := F.predictable
  change @Measurable ((ι × Ω) × ι) (ι × Ω) inferInstance F.predictable _
  unfold Filtration.predictable
  apply measurable_generateFrom
  rintro _ (⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩)
  · have hBot := mo335313_predictable_bot F hA
    have hAbove := mo335313_predictable_above F ⊥ hA
    have hAll : MeasurableSet ((univ : Set ι) ×ˢ A) := by
      rw [← Ici_bot, ← Ioi_union_left, union_prod]
      exact hAbove.union hBot
    have h := (hBot.prod (MeasurableSet.univ : MeasurableSet (univ : Set ι))).union
      (hAll.prod (measurableSet_singleton (⊥ : ι)))
    convert h using 1
    ext p
    simp only [mem_preimage, mem_prod, mem_singleton_iff, min_eq_bot, mem_union,
      mem_univ, and_true, true_and, or_and_right]
    tauto
  · have h := (mo335313_predictable_above F a hA).prod (hIoi a)
    convert h using 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ioi, lt_min_iff]
    exact and_right_comm

theorem mo335313_measurable_time {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ≥0)
    (F : Filtration (Iic T) m) :
    @Measurable (Iic T × Ω) (Iic T) F.predictable inferInstance Prod.fst := by
  letI : MeasurableSpace (Iic T × Ω) := F.predictable
  apply measurable_of_Ioi
  intro a
  convert mo335313_predictable_above F a (A := univ) (@MeasurableSet.univ Ω (F a)) using 1
  ext p
  simp

theorem mo335313_predictable_le_prod {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ≥0)
    (F : Filtration (Iic T) m) :
    F.predictable ≤ (inferInstance : MeasurableSpace (Iic T × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (F.le _ _ hA)
  · exact measurableSet_Ioi.prod (F.le _ _ hA)

theorem mo335313_time_finite (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := by
  let f : Iic T → ℝ := fun t => ((t : ℝ≥0) : ℝ)
  have hIic : MeasurableSet (Iic T) :=
    measurable_subtype_coe (measurableSet_Iic (a := (T : ℝ)))
  have hEmb : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (s := Ici (0 : ℝ)) measurableSet_Ici).comp
      (MeasurableEmbedding.subtype_coe hIic)
  have hRange : f '' univ ⊆ Icc (0 : ℝ) (T : ℝ) := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨NNReal.coe_nonneg t.1, t.2⟩
  constructor
  change ((volume : Measure ℝ).comap f) univ < ∞
  rw [hEmb.comap_apply]
  apply lt_of_le_of_lt (measure_mono hRange)
  simp [Real.volume_Icc]

theorem mo335313_integrable_paths {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    (T : ℝ≥0) (X : Iic T → Ω → E)
    (hX : StronglyMeasurable (Function.uncurry X))
    (hBound : (⨆ t : Iic T, ∫⁻ ω, ‖X t ω‖ₑ ∂P) < ∞) :
    ∀ᵐ ω ∂P, Integrable (fun s => X s ω) (timeMeasure T) := by
  letI : IsFiniteMeasure (timeMeasure T) := mo335313_time_finite T
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hInt : Integrable (Function.uncurry X) ((timeMeasure T).prod P) := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hX.measurable.enorm.aemeasurable]
    refine lt_of_le_of_lt
      (lintegral_mono (g := fun _ => ⨆ t : Iic T, ∫⁻ ω, ‖X t ω‖ₑ ∂P) ?_) ?_
    · exact fun t => le_iSup (fun s : Iic T => ∫⁻ ω, ‖X s ω‖ₑ ∂P) t
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hBound (measure_lt_top _ _)
  exact hInt.prod_left_ae

theorem mo335313_predictable_integral {Ω E : Type*} [m : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0)
    (F : Filtration (Iic T) m) (X : Iic T → Ω → E)
    (hX : IsStronglyPredictable F X) :
    IsStronglyPredictable F (fun t ω => ∫ s in Iic t, X s ω ∂(timeMeasure T)) := by
  letI : IsFiniteMeasure (timeMeasure T) := mo335313_time_finite T
  letI : MeasurableSpace (Iic T × Ω) := F.predictable
  change StronglyMeasurable (Function.uncurry X) at hX
  change StronglyMeasurable (fun p : Iic T × Ω =>
    ∫ s in Iic p.1, X s p.2 ∂(timeMeasure T))
  -- The cap leaves the integrand unchanged on the domain of integration.
  let D : Set ((Iic T × Ω) × Iic T) := {p | p.2 ≤ p.1.1}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_snd ((mo335313_measurable_time T F).comp measurable_fst)
  let g : (Iic T × Ω) × Iic T → E :=
    D.indicator ((Function.uncurry X) ∘ fun p => (min p.1.1 p.2, p.1.2))
  have hg : StronglyMeasurable g :=
    (hX.comp_measurable (mo335313_measurable_min F fun _ => measurableSet_Ioi)).indicator hD
  have hG : StronglyMeasurable (fun p : Iic T × Ω => ∫ s, g (p, s) ∂(timeMeasure T)) :=
    StronglyMeasurable.integral_prod_right (f := fun p s => g (p, s)) hg
  convert hG using 1
  funext p
  rw [← integral_indicator measurableSet_Iic]
  apply congrArg (fun f : Iic T → E => ∫ s, f s ∂(timeMeasure T))
  funext s
  by_cases hs : s ≤ p.1 <;> simp [g, D, hs]

theorem OMA.solution : @OMA.S_mo_335313.claim := by
  intro Ω m P hP E hE hSpace hComplete hSep T F X hX hBound
  have hAll : StronglyMeasurable (Function.uncurry X) :=
    (show @StronglyMeasurable (Iic T × Ω) E _ F.predictable (Function.uncurry X) from hX).mono
      (mo335313_predictable_le_prod T F)
  refine ⟨fun t ω => ∫ s in Iic t, X s ω ∂(timeMeasure T),
    mo335313_predictable_integral T F X hX, ?_⟩
  intro t
  filter_upwards [mo335313_integrable_paths P T X hAll hBound] with ω hω
  exact ⟨hω.integrableOn, rfl⟩
