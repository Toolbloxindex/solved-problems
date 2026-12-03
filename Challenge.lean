module

public import Mathlib

/-!
# A trivial cofibration that is not a transfinite horn attachment

A Quillen trivial cofibration of simplicial sets need not itself be a transfinite composition of pushouts of the generating horn inclusions.

Mathematical source: https://mathoverflow.net/questions/188003
-/

@[expose] public section

namespace OMA.S_mo_188003

open CategoryTheory

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X Y : SSet.{u}) (f : X ⟶ Y),
    (SSet.anodyneExtensions f →
      MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts f)

end OMA.S_mo_188003

theorem OMA.disproof : ¬ (@OMA.S_mo_188003.claim) := by
  sorry
