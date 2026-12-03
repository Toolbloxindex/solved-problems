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

theorem OMA.disproof : ¬ (@OMA.S_mo_484931.claim) := by
  sorry
