import Mathlib

/-!
# Predictability of the time integral of a process

Source: https://mathoverflow.net/questions/335313 (user2379888, 2019-07-02; CC BY-SA).
Credit: @Toolbloxindex

For a predictable process with values in a separable Banach space and a uniform bound on the expected norm up to a finite time horizon, the question asks “I want to prove that $Y(t) = \int_0^t X(s)ds$ exists (at least a.s.) and is predictable.” The predictable process agrees almost surely at each fixed time with the pathwise Bochner integral, which exists almost surely at that time.

Conventions: The time horizon is a nonnegative real `T`, and times range over its closed initial interval in `ℝ≥0`. Time is measured by real Lebesgue measure pulled back along the inclusion of that interval in `ℝ`. Integration at `t` uses the closed interval up to `t`, with endpoints of Lebesgue measure zero. The state space is a separable real Banach space. The sample space carries a probability measure and a Mathlib `Filtration` indexed by the time interval. Predictability uses Mathlib's `IsStronglyPredictable`, which is equivalent to Borel measurability for the predictable σ-algebra in this separable state space. Expected norms use the extended nonnegative Lebesgue integral, and their supremum is strictly less than infinity. Pathwise existence is expressed by `IntegrableOn` and agreement uses the Bochner set integral on that same interval.

Not stated here: The proposed argument through progressive measurability and adaptedness, the continuity estimate, the indicator representation on a common time interval, and the proposed use of predictable versions within Picard iteration.
-/

namespace OMA.S_mo_335313

open MeasureTheory
open scoped ENNReal NNReal

universe u v

/-- Lebesgue measure on the closed interval of times from zero through `T`. -/
noncomputable def timeMeasure (T : ℝ≥0) : Measure (Set.Iic T) :=
  (volume : Measure ℝ).comap (fun t : Set.Iic T => ((t : ℝ≥0) : ℝ))

theorem main :
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E] (T : ℝ≥0)
      (𝓕 : Filtration (Set.Iic T) ‹MeasurableSpace Ω›) (X : Set.Iic T → Ω → E),
      (IsStronglyPredictable 𝓕 X →
        ((⨆ t : Set.Iic T, ∫⁻ ω, ‖X t ω‖ₑ ∂P) < ∞) →
        ∃ Y : Set.Iic T → Ω → E, IsStronglyPredictable 𝓕 Y ∧
          ∀ t, ∀ᵐ ω ∂P,
            IntegrableOn (fun s => X s ω) (Set.Iic t) (timeMeasure T) ∧
            Y t ω = ∫ s in Set.Iic t, X s ω ∂(timeMeasure T)) := by sorry

end OMA.S_mo_335313
