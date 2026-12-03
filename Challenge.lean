module

public import Mathlib

/-!
# Tor vanishing for pullbacks from separate factors

For coherent sheaves on two schemes over the complex numbers, all positive-degree Tor groups between their pullbacks to the product vanish at every stalk.

Mathematical source: https://mathoverflow.net/questions/369542
-/

@[expose] public section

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

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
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
                    (moduleStalk ((Scheme.Modules.pullback q).obj F) z)))))

end OMA.S_mo_369542

theorem OMA.solution : @OMA.S_mo_369542.claim := by
  sorry
