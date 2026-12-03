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

theorem OMA.solution : @OMA.S_mo_335313.claim := by
  sorry
