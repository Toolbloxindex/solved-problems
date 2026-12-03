import Mathlib

/-!
# Preservation of regularity when inverting morphisms

Source: https://mathoverflow.net/questions/143277 (Fede, 2013-09-26; CC BY-SA).
Credit: @Toolbloxindex

Starting with a regular category, having a right calculus of fractions in it, is the resulting category of fractions regular?

Conventions: The category has arbitrary object and morphism universes. Regularity means having all finite limits, admitting a regular epimorphism followed by a monomorphism as a factorization of each morphism, and having regular epimorphisms stable under pullback along arbitrary morphisms. Mathlib supplies `HasFiniteLimits`, `IsRegularEpi` (being a coequalizer of a parallel pair), `MorphismProperty.HasFactorization`, `MorphismProperty.monomorphisms`, and `MorphismProperty.IsStableUnderBaseChange`. The denominators form an arbitrary `MorphismProperty` `W` satisfying Mathlib's `HasRightCalculusOfFractions`, with fractions represented by spans whose leg to the source lies in `W`. The category of fractions is Mathlib's `W.Localization`.

Not stated here: The accompanying request for references.
-/

namespace OMA.S_mo_143277

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A regular category has finite limits and regular epi–mono factorizations,
with regular epimorphisms stable under pullback. -/
def IsRegularCategory (C : Type u) [Category.{v} C] : Prop :=
  let regularEpis : MorphismProperty C := fun _ _ f => IsRegularEpi f
  HasFiniteLimits C ∧
    regularEpis.HasFactorization (MorphismProperty.monomorphisms C) ∧
    regularEpis.IsStableUnderBaseChange

theorem main :
    ∀ (C : Type u) [Category.{v} C],
      (IsRegularCategory C → ∀ (W : MorphismProperty C),
        (W.HasRightCalculusOfFractions → IsRegularCategory W.Localization)) := by
  sorry

end OMA.S_mo_143277
