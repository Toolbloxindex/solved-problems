import Mathlib

/-!
# Torsion-free injective quasi-coherent sheaves

Source: https://mathoverflow.net/questions/68787 (Gholam, 2011-06-25; CC BY-SA).
Credit: @Toolbloxindex

For an integral scheme $X$, let ${\cal K}_X$ be the quasi-coherent sheaf of rational functions.
Is any torsion free qusai-coherent injective sheaf of the form $\oplus_{I}{\cal K}_X$ for some index set $I$?

Conventions: `Scheme` and `IsIntegral` model integral schemes. Quasi-coherent modules form the full
subcategory of `Scheme.Modules` defined by `SheafOfModules.IsQuasicoherent`, and injectivity is
`CategoryTheory.Injective` in that subcategory. Torsion-freeness means `Module.IsTorsionFree`
for the section module over the section ring on every nonempty open. The rational-function sheaf
is the pushforward of the structure module along the canonical map from the spectrum of the
generic stalk. It is the sheaf determined on the nonempty affine basis by the fraction fields
of the section rings. Its section module on the empty open is zero. The direct sum is the
coproduct in `Scheme.Modules`, with isomorphism as an $\mathcal O_X$-module.
Schemes, coefficient modules, and index types use the same arbitrary
universe `u`. The index type may be empty.

Not stated here: The introductory classification of injective modules over a domain and the
answer's locally Noetherian classification by injective hulls, including its support and
generic-summand assertions.
-/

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

theorem main :
    ∀ (X : Scheme.{u}) [IsIntegral X] (F : (quasiCoherent X).FullSubcategory),
      (torsionFree F.obj → (Injective F →
        ∃ I : Type u, Nonempty (F.obj ≅ ∐ fun _ : I => rationalFunctions X))) := by
  sorry

end OMA.S_mo_68787
