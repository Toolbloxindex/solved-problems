import Mathlib

/-!
# Vanishing of self-extensions under restriction to a finite-index subgroup

Source: https://mathoverflow.net/questions/416063 (H. Ali, 2022-02-13; CC BY-SA).
Credit: @Toolbloxindex

Let $G$ be an arbitrary group and $R$ a commutative ring. Let $X$ be a
finitely generated left $RG$-module with $Ext^i_{RG}(X, X)=0$ for every
$i\geq 1$, and let $H\leq G$ have finite index. “If I assume further that $RG$ is left Noetherian, then I want to know if $Ext^i_{RH}(X, X)=0$ holds” for every $i\geq 1$, with $X$ regarded as an $RH$-module by restriction.

Conventions: Rings have an identity and modules are unital left modules.
The group ring is Mathlib's `MonoidAlgebra`, and `X` is a `ModuleCat` object.
The ring, group and module carrier have independent universes. Finite
generation is `Module.Finite`, finite index is `Subgroup.FiniteIndex`,
and left Noetherianity is `IsNoetherianRing`. The restricted module is the
image under `ModuleCat.restrictScalars` along the group-ring homomorphism
induced by the subgroup inclusion. Degrees are natural numbers. Vanishing
means that `Abelian.Ext` is a subsingleton, since it has a zero element.

Not stated here: The tentative bimodule argument and its proposed isomorphisms.
-/

namespace OMA.S_mo_416063

open CategoryTheory

universe u v w

theorem main :
    ∀ (G : Type v) [Group G] (R : Type u) [CommRing R]
      (X : ModuleCat.{w} (MonoidAlgebra R G)) [Module.Finite (MonoidAlgebra R G) X],
      letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R G))
      ((∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext X X i))) →
        ∀ (H : Subgroup G) [H.FiniteIndex],
          (IsNoetherianRing (MonoidAlgebra R G) →
            let XH : ModuleCat.{w} (MonoidAlgebra R H) :=
              (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X
            letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R H))
            ∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext XH XH i)))) := by sorry

end OMA.S_mo_416063
