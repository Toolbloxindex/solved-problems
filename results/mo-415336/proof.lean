import OMAStatements.S_mo_415336

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_mo_415336

namespace OMAProof_mo_415336

abbrev cycle : EnrichedCategory (Type 0) Unit where
  Hom _ _ := Fin 3
  id _ := TypeCat.ofHom fun _ => 0
  comp _ _ _ := TypeCat.ofHom fun p : Fin 3 × Fin 3 => p.1 + p.2
  id_comp _ _ := by
    apply TypeCat.homEquiv.injective
    funext x
    change 0 + x = x
    exact zero_add x
  comp_id _ _ := by
    apply TypeCat.homEquiv.injective
    funext x
    change x + 0 = x
    exact add_zero x
  assoc _ _ _ _ := by
    apply TypeCat.homEquiv.injective
    funext p
    rcases p with ⟨x, y, z⟩
    change (x + y) + z = x + (y + z)
    exact add_assoc x y z

def orbit (x : Fin 3) : Bool := x == 0

def orbitHom (X Y : Unit) : cycle.Hom X Y ⟶ Bool := TypeCat.ofHom orbit

lemma eqToHom_injective {X Y : Type} (e : X = Y) :
    Function.Injective (fun x => (eqToHom e : X ⟶ Y) x) := by
  subst Y
  intro x y h
  exact h

lemma noDescent (E : EnrichedCategory (Type 0) Unit) (e : E.Hom = fun _ _ => Bool)
    (hp : PreservesEnrichment cycle E (fun X Y =>
      orbitHom X Y ≫ eqToHom (congrFun (congrFun e X) Y).symm)) : False := by
  let i : Bool ⟶ E.Hom () () := eqToHom (congrFun (congrFun e ()) ()).symm
  let m := E.comp () () ()
  let q : Fin 3 → E.Hom () () := fun x => i (orbit x)
  have hc : ∀ a b : Fin 3, q (a + b) = m (q a, q b) := by
    intro a b
    exact congrArg (fun k : (Fin 3 × Fin 3) ⟶ E.Hom () () => k (a, b)) (hp.2 () () ())
  have h12 : q 1 = q 2 := congrArg (fun b : Bool => i b) (show orbit 1 = orbit 2 by decide)
  have h := (hc 1 1).trans ((congrArg (fun b => m (q 1, b)) h12).trans (hc 1 2).symm)
  exact (by decide : orbit ((1 : Fin 3) + 1) ≠ orbit ((1 : Fin 3) + 2))
    (eqToHom_injective (congrFun (congrFun e ()) ()).symm h)

def inversion : (Fin 3 : Type) ⟶ Fin 3 := TypeCat.ofHom fun x => -x

lemma identity_preserves :
    PreservesEnrichment cycle cycle (fun X Y => 𝟙 (cycle.Hom X Y)) := by
  constructor
  · intro X
    exact Category.comp_id _
  · intro X Y Z
    simp

lemma inversion_preserves : PreservesEnrichment cycle cycle (fun _ _ => inversion) := by
  constructor
  · intro X
    apply TypeCat.homEquiv.injective
    funext x
    change -(0 : Fin 3) = 0
    decide
  · intro X Y Z
    apply TypeCat.homEquiv.injective
    funext p
    change Fin 3 × Fin 3 at p
    rcases p with ⟨a, b⟩
    change -(a + b) = -a + -b
    exact neg_add a b

lemma orbit_coequalizer (X Y : Unit) :
    IsCoequalizer (𝟙 (cycle.Hom X Y)) inversion (orbitHom X Y) := by
  change IsCoequalizer (𝟙 (Fin 3 : Type)) inversion (TypeCat.ofHom orbit)
  constructor
  · apply TypeCat.homEquiv.injective
    funext x
    change orbit x = orbit (-x)
    fin_cases x <;> decide
  · intro Z k hk
    have h12 : k (1 : Fin 3) = k (2 : Fin 3) :=
      congrArg (fun l : (Fin 3 : Type) ⟶ Z => l 1) hk
    refine ⟨TypeCat.ofHom (fun b => if b then k (0 : Fin 3) else k 1), ?_, ?_⟩
    · apply TypeCat.homEquiv.injective
      funext x
      change (if orbit x then k (0 : Fin 3) else k 1) = k x
      fin_cases x
      · rfl
      · rfl
      · exact h12
    · intro l hl
      apply TypeCat.homEquiv.injective
      funext b
      cases b
      · exact congrArg (fun j : (Fin 3 : Type) ⟶ Z => j 1) hl
      · exact congrArg (fun j : (Fin 3 : Type) ⟶ Z => j 0) hl

end OMAProof_mo_415336

open OMAProof_mo_415336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro claim
  obtain ⟨E, e, hp⟩ := @claim (Type 0) inferInstance inferInstance inferInstance
    inferInstance inferInstance Unit cycle cycle
    (fun _ _ => 𝟙 _) (fun _ _ => inversion) (fun _ _ => 𝟙 _)
    identity_preserves inversion_preserves identity_preserves
    (fun _ _ => Category.id_comp _) (fun _ _ => Bool) orbitHom orbit_coequalizer
  exact noDescent E e hp
