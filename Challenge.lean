module

public import Mathlib

/-!
# Self-extensions can appear on restriction to finite index

A finitely generated module over a left-Noetherian group ring can have all positive-degree self-extensions vanish while a positive-degree self-extension survives after restriction to a finite-index subgroup.

Mathematical source: https://mathoverflow.net/questions/416063
-/

@[expose] public section

namespace OMA.S_mo_416063

open CategoryTheory

universe u v w

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (G : Type v) [Group G] (R : Type u) [CommRing R]
      (X : ModuleCat.{w} (MonoidAlgebra R G)) [Module.Finite (MonoidAlgebra R G) X],
      letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R G))
      ((∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext X X i))) →
        ∀ (H : Subgroup G) [H.FiniteIndex],
          (IsNoetherianRing (MonoidAlgebra R G) →
            let XH : ModuleCat.{w} (MonoidAlgebra R H) :=
              (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X
            letI := HasExt.standard (ModuleCat.{w} (MonoidAlgebra R H))
            ∀ i : ℕ, (1 ≤ i → Subsingleton (Abelian.Ext XH XH i))))

end OMA.S_mo_416063

theorem OMA.disproof : ¬ (@OMA.S_mo_416063.claim) := by
  sorry
