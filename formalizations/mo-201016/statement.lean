import Mathlib

/-!
# Connectedness of fibers for flat, proper morphisms

Source: https://mathoverflow.net/questions/201016 (user45397, 2015-03-25; CC BY-SA).
Credit: @Toolbloxindex

Let $f:X \to Y$ be a flat proper morphism of noetherian schemes of finite type over a field. Assume that $Y$ is an integral scheme and the generic fiber of $f$ is irreducible of dimension $1$. Is it then true that every closed fiber of $f$ is connected?

Conventions: The ground field $k$ is arbitrary. The schemes are over `Spec (CommRingCat.of k)`, with structure maps `sY` and `f ≫ sY` for $Y$ and $X$ respectively. Finite type means `LocallyOfFiniteType` and `QuasiCompact` for each structure map. Noetherian, flat, proper and integral use Mathlib's scheme predicates. The generic point is `genericPoint` of the integral base, and a closed point is a point whose singleton is closed. Every fiber is `Scheme.Hom.fiber` over the point's residue field. Irreducibility, Krull dimension and connectedness are measured on the underlying topological space of that fiber by `IrreducibleSpace`, `topologicalKrullDim` and `ConnectedSpace`.

Not stated here: The geometric connectedness variant and the follow-up about a geometrically connected generic fiber over an algebraically closed ground field, both discussed in the comments.
-/

namespace OMA.S_mo_201016

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

theorem main :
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
            ∀ y : Y, (IsClosed ({y} : Set Y) → ConnectedSpace ↥(f.fiber y)))) := by
  sorry

end OMA.S_mo_201016
