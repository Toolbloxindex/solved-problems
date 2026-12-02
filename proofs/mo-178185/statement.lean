import Mathlib

/-!
# Extending a finite morphism from a dense open subscheme

Source: https://mathoverflow.net/questions/178185 (Question Mark, 2014-08-09; CC BY-SA).
Credit: @Toolbloxindex

Fix a scheme $S$, a quasi-compact open dense subscheme $U$ of $S$, and a finite
surjective morphism $X \rightarrow U$. Does there exist a finite morphism $Y \rightarrow S$ such that the $U$-scheme $Y_U$ is isomorphic to $X$?

Conventions: All schemes are Mathlib schemes in a common universe. A member of
`S.Opens` gives the open subscheme with its canonical inclusion. Quasi-compactness
is `IsCompact` of the open subset of the underlying space, and density is `Dense`
in that space. Finiteness and surjectivity use the Mathlib predicates `IsFinite`
and `AlgebraicGeometry.Surjective`. The pullback along the inclusion represents
base change. Its second projection and the given map to $U$ are objects of
`Over U.toScheme`, where `Nonempty` of the isomorphism type expresses existence
of an isomorphism over $U$.

Not stated here: The optional Noetherian and finite-presentation versions, the version
with quasi-compact and quasi-separated $S$ discussed in a comment, and the proposed
construction using integral elements.
-/

namespace OMA.S_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ∀ (S : Scheme.{u}) (U : S.Opens),
      (IsCompact (U : Set S) →
        (Dense (U : Set S) →
          ∀ (X : Scheme.{u}) (f : X ⟶ U.toScheme),
            (IsFinite f →
              (AlgebraicGeometry.Surjective f →
                ∃ (Y : Scheme.{u}) (g : Y ⟶ S),
                  IsFinite g ∧ Nonempty (Over.mk (pullback.snd g U.ι) ≅ Over.mk f))))) := by
  sorry

end OMA.S_mo_178185
