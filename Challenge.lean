module

public import Mathlib

/-!
# A finite morphism that cannot be extended from a dense open

A finite surjection onto a quasi-compact dense open subscheme need not arise by pulling back a finite morphism over the ambient scheme.

Mathematical source: https://mathoverflow.net/questions/178185
-/

@[expose] public section

namespace OMA.S_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (S : Scheme.{u}) (U : S.Opens),
      (IsCompact (U : Set S) →
        (Dense (U : Set S) →
          ∀ (X : Scheme.{u}) (f : X ⟶ U.toScheme),
            (IsFinite f →
              (AlgebraicGeometry.Surjective f →
                ∃ (Y : Scheme.{u}) (g : Y ⟶ S),
                  IsFinite g ∧ Nonempty (Over.mk (pullback.snd g U.ι) ≅ Over.mk f)))))

end OMA.S_mo_178185

theorem OMA.disproof : ¬ (@OMA.S_mo_178185.claim) := by
  sorry
