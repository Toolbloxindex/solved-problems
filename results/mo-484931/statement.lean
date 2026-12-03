import Mathlib

/-!
# Universally measurable images of universally measurable subsets of ℝ

Source: https://mathoverflow.net/questions/484931 (rfloc, 2024-12-28; CC BY-SA).
Credit: @Toolbloxindex

Let $X\subseteq \mathbb{R}$ be a universally measurable set and $f:X\to \mathbb{R}$ a measurable function. How can I show that $f(X)$ is universally measurable?

Conventions: The ambient space and codomain are `ℝ` with Mathlib's Borel measurable space.
The domain of `f` is the subtype of points of `X : Set ℝ` with the induced measurable
space. The function is `Measurable`, and its image is `Set.range f`. A real set is
universally measurable if it is `NullMeasurableSet` for every finite Borel measure
on `ℝ`, with finiteness expressed by `IsFiniteMeasure`. This means measurability
in the completion of each such measure.

Not stated here: Sazonov's characterization by perfect measures and the result in
the edit about countably generated measurable spaces with the σ-algebra induced by `f`.
-/

namespace OMA.S_mo_484931

open MeasureTheory

/-- A set of reals is measurable in the completion of every finite Borel measure. -/
def UniversallyMeasurable (s : Set ℝ) : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], NullMeasurableSet s μ

theorem main :
    ∀ (X : Set ℝ), (UniversallyMeasurable X →
      ∀ (f : X → ℝ), (Measurable f → UniversallyMeasurable (Set.range f))) := by
  sorry

end OMA.S_mo_484931
