module

public import Mathlib

/-!
# Torsion-free injective quasi-coherent sheaves

On an integral scheme, a quasi-coherent sheaf that is torsion-free and injective in the quasi-coherent category is isomorphic to a direct sum of copies of the sheaf of rational functions.

Mathematical source: https://mathoverflow.net/questions/68787
-/

@[expose] public section

namespace OMA.S_mo_68787

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The property defining the full subcategory of quasi-coherent sheaves of modules on a scheme. -/
def quasiCoherent (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun F => SheafOfModules.IsQuasicoherent F

/-- On every nonempty open, the sections are torsion-free over the ring of regular functions. -/
def torsionFree {X : Scheme.{u}} (F : X.Modules) : Prop :=
  ∀ (U : X.Opens), (U ≠ ⊥ → Module.IsTorsionFree Γ(X, U) Γ(F, U))

/-- The sheaf of rational functions obtained from the structure module of the generic point. -/
noncomputable def rationalFunctions (X : Scheme.{u}) [IsIntegral X] : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecStalk (genericPoint X))).obj
    (SheafOfModules.unit _)

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Scheme.{u}) [IsIntegral X] (F : (quasiCoherent X).FullSubcategory),
      (torsionFree F.obj → (Injective F →
        ∃ I : Type u, Nonempty (F.obj ≅ ∐ fun _ : I => rationalFunctions X)))

end OMA.S_mo_68787

theorem OMA.solution : @OMA.S_mo_68787.claim := by
  sorry
