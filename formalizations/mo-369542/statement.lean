import Mathlib

/-!
# Tor and inverse images

Source: https://mathoverflow.net/questions/369542 (Hephaistos, 2020-08-19; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ and $Y$ be schemes over $\mathbb C$, let $E$ and $F$ be coherent sheaves
on $X$ and $Y$ respectively, and let $p$ and $q$ be the projections from
their product over $\mathbb C$. Is it always true that $\text{Tor}^i(p^*(E),q^*(F))=0$ for $i>0$ ?

Conventions: A scheme over $\mathbb C$ is a Mathlib `Scheme` with a morphism to
`Spec` of the complex field, universe-lifted to the schemes' universe. The
product over that base is the categorical pullback. Coherent sheaves are
quasi-coherent structure-sheaf modules whose sections on each affine open
form a finite module with finitely generated relations for every map from
a finite free module. Inverse images use `Scheme.Modules.pullback`. Tor
has natural-number homological degree. Tor-sheaf vanishing is expressed
stalkwise using `IsZero` of Mathlib's `Tor` in the category of modules over
the structure sheaf's local ring at each point of the product.

Not stated here: The comment’s affine freeness and resolution argument, and its
references to more general Tor independence.
-/

namespace OMA.S_mo_369542

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- Coherence of a sheaf of modules, expressed by quasi-coherence and
coherence of its modules of sections on affine opens. -/
def IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent M ∧
    ∀ (U : X.Opens), (IsAffineOpen U →
      let R := X.ringCatSheaf.obj.obj (op U)
      let N := M.val.obj (op U)
      Module.Finite R N ∧
        ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] N), Module.Finite R f.ker)

/-- The stalk of a sheaf of modules, with scalars in the commutative
structure sheaf's stalk via the canonical comparison of ring stalks. -/
noncomputable def moduleStalk {X : Scheme.{u}} (M : X.Modules) (x : X) :
    ModuleCat.{u} (X.presheaf.stalk x) :=
  let A := TopCat.Presheaf.stalk X.ringCatSheaf.obj x
  let N := TopCat.Presheaf.stalk M.val.presheaf x
  letI : Module A N := inferInstance
  let comparison :
      (forget₂ CommRingCat RingCat).obj (X.presheaf.stalk x) ≅ A :=
    preservesColimitIso (forget₂ CommRingCat RingCat)
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)
  letI : Module (X.presheaf.stalk x) N :=
    Module.compHom N comparison.hom.hom
  ModuleCat.of (X.presheaf.stalk x) N

theorem main :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℂ)))
        (g : Y ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))) (E : X.Modules),
      (IsCoherent E →
        ∀ F : Y.Modules, (IsCoherent F →
          let Z := pullback f g
          let p : Z ⟶ X := pullback.fst f g
          let q : Z ⟶ Y := pullback.snd f g
          ∀ i : ℕ, (0 < i →
            ∀ z : Z,
              IsZero
                (((Tor (ModuleCat.{u} (Z.presheaf.stalk z)) i).obj
                  (moduleStalk ((Scheme.Modules.pullback p).obj E) z)).obj
                    (moduleStalk ((Scheme.Modules.pullback q).obj F) z))))) := by
  sorry

end OMA.S_mo_369542
