import OMAStatements.S_mo_415363

open CategoryTheory
open OMA.S_mo_415363

universe u

namespace OMA.Mo415363

theorem noSmallLifts (C : Type u) [Category.{u} C] (X : C) :
    ¬ HasRepresentableLifts C X := by
  intro lifts
  let S := Σ Y : C, Y ⟶ X
  obtain ⟨Y, _, e, _⟩ := lifts X (Set S) (fun _ => 𝟙 X)
  let embed : Set S → S := fun s => ⟨Y, e.symm s⟩
  apply Function.cantor_injective embed
  intro s t h
  apply e.symm.injective
  change (⟨Y, e.symm s⟩ : S) = ⟨Y, e.symm t⟩ at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem oppositeTypeHom_ext {A B : (Type u)ᵒᵖ} {f g : A ⟶ B}
    (h : ∀ b : B.unop, f.unop b = g.unop b) : f = g := by
  apply Quiver.Hom.unop_inj
  ext b
  exact h b

def pointEquiv (A : (Type u)ᵒᵖ) :
    (A ⟶ Opposite.op (PUnit : Type u)) ≃ A.unop where
  toFun a := a.unop PUnit.unit
  invFun x := Quiver.Hom.op (TypeCat.ofHom (fun _ : PUnit => x))
  left_inv a := by
    apply oppositeTypeHom_ext
    intro b
    cases b
    rfl
  right_inv _ := rfl

theorem oppositeTypeLifts :
    HasRepresentableLifts (Type u)ᵒᵖ (Opposite.op (PUnit : Type u)) := by
  intro A Y' f'
  let Y : (Type u)ᵒᵖ := Opposite.op Y'
  let f : A ⟶ Y := Quiver.Hom.op (TypeCat.ofHom (fun y : Y' => pointEquiv A (f' y)))
  refine ⟨Y, f, pointEquiv Y, ?_, ?_⟩
  · intro a
    apply (pointEquiv A).injective
    rfl
  · intro Z g v' hv'
    let v : Y ⟶ Z := Quiver.Hom.op (TypeCat.ofHom
      (fun z : Z.unop => pointEquiv Y (v' ((pointEquiv Z).symm z))))
    have hv (a : Z ⟶ Opposite.op (PUnit : Type u)) : v' a = v ≫ a := by
      apply (pointEquiv Y).injective
      change pointEquiv Y (v' a) =
        pointEquiv Y (v' ((pointEquiv Z).symm (pointEquiv Z a)))
      rw [Equiv.symm_apply_apply]
    refine ⟨v, ⟨?_, hv⟩, ?_⟩
    · apply oppositeTypeHom_ext
      intro z
      obtain ⟨a, rfl⟩ := (pointEquiv Z).surjective z
      have h : (f ≫ v) ≫ a = g ≫ a := by
        rw [Category.assoc, ← hv a]
        exact hv' a
      exact congrArg (pointEquiv A) h
    · intro w hw
      apply oppositeTypeHom_ext
      intro z
      obtain ⟨a, rfl⟩ := (pointEquiv Z).surjective z
      exact congrArg (pointEquiv Y) ((hw.2 a).symm.trans (hv a))

end OMA.Mo415363

theorem OMA.solution : type_of% @OMA.S_mo_415363.main :=
  ⟨OMA.Mo415363.noSmallLifts, OMA.Mo415363.oppositeTypeLifts⟩
