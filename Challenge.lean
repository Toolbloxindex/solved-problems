module

public import Mathlib

/-!
# A disconnected closed fiber despite an irreducible generic fiber

A flat proper morphism satisfying the stated finite-type and Noetherian assumptions over a field can have an irreducible one-dimensional generic fiber and a disconnected closed fiber.

Mathematical source: https://mathoverflow.net/questions/201016
-/

@[expose] public section

namespace OMA.S_mo_201016

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (f : X ⟶ Y)
      (sY : Y ⟶ Spec (CommRingCat.of k)),
      (Flat f →
        IsProper f →
        IsNoetherian X →
        IsNoetherian Y →
        LocallyOfFiniteType (f ≫ sY) →
        QuasiCompact (f ≫ sY) →
        LocallyOfFiniteType sY →
        QuasiCompact sY →
        ∀ [IsIntegral Y],
          (IrreducibleSpace ↥(f.fiber (genericPoint ↥Y)) →
            topologicalKrullDim ↥(f.fiber (genericPoint ↥Y)) = 1 →
            ∀ y : Y, (IsClosed ({y} : Set Y) → ConnectedSpace ↥(f.fiber y))))

end OMA.S_mo_201016

theorem OMA.disproof : ¬ (@OMA.S_mo_201016.claim) := by
  sorry
