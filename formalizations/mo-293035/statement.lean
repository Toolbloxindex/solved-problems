import Mathlib

/-!
# Dimension of irreducible components after field extension

Source: https://mathoverflow.net/questions/293035 (Davide Cesare Veniani, 2018-02-15; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be an integral scheme of finite type over a field $k$, let $k'$ be a field
extension of $k$, and let $X' = X\otimes_k k'$. "Why does each irreducible component of $X'$ have the same dimension of $X$?"
The claim is that every irreducible component of $X'$ has dimension equal to that of $X$.

Conventions: The fields and the scheme use a common universe. A scheme over $k$ has a
structure morphism to `Spec (.of k)`. Integrality is `IsIntegral` and finite type means
the structure morphism is both `LocallyOfFiniteType` and `QuasiCompact`. An extension
has an `Algebra k k'` structure, whose field homomorphism induces the map on spectra
used in the scheme pullback. Components are the maximal irreducible subsets given
by `irreducibleComponents`. Each has the subspace topology, and both dimensions are
`topologicalKrullDim`, valued in `WithBot ℕ∞`.

Not stated here: The introductory observation about possible failure of integrality
after base change and the auxiliary claims in the comments about finite extensions,
geometric irreducibility, Galois actions, and local dimensions.
-/

namespace OMA.S_mo_293035

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)),
      (IsIntegral X → LocallyOfFiniteType f → QuasiCompact f →
        ∀ (k' : Type u) [Field k'] [Algebra k k'],
          let X' := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k')))
          ∀ (Z : Set X'),
            (Z ∈ irreducibleComponents X' → topologicalKrullDim ↥Z = topologicalKrullDim X)) := by
  sorry

end OMA.S_mo_293035
