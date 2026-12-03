-- sprint: S140
-- model: gpt-6.2-sol
-- The checked hereditary transition category is adapted from sprint S126.
import OMAStatements.S_mo_498243
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.CategoryTheory.Elements
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Limits.EssentiallySmall

open CategoryTheory CategoryTheory.Limits

namespace Mo498243

universe u v u' v'
variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

structure IsoData (L R : A ⥤ B) where
  obj : A
  transition : L.obj obj ≅ R.obj obj

namespace IsoData

variable {L R : A ⥤ B}

structure Hom (X Y : IsoData L R) where
  hom : X.obj ⟶ Y.obj
  comm : L.map hom ≫ Y.transition.hom = X.transition.hom ≫ R.map hom

theorem Hom.ext {X Y : IsoData L R} (f g : Hom X Y) (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (IsoData L R) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp {X Y Z} f g := ⟨f.hom ≫ g.hom, by
    rw [L.map_comp, R.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc]⟩
  id_comp f := Hom.ext _ _ (Category.id_comp f.hom)
  comp_id f := Hom.ext _ _ (Category.comp_id f.hom)
  assoc f g h := Hom.ext _ _ (Category.assoc f.hom g.hom h.hom)

abbrev forget (L R : A ⥤ B) : IsoData L R ⥤ A where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget L R).Faithful where
  map_injective h := Hom.ext _ _ h

theorem inverse_comm {X Y : IsoData L R} (f : X ⟶ Y) :
    R.map f.hom ≫ Y.transition.inv = X.transition.inv ≫ L.map f.hom := by
  rw [← cancel_mono Y.transition.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, f.comm, Iso.inv_hom_id_assoc]

def mkIso {X Y : IsoData L R} (e : X.obj ≅ Y.obj)
    (h : L.map e.hom ≫ Y.transition.hom = X.transition.hom ≫ R.map e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_mono (R.map e.hom), Category.assoc, ← h, ← Category.assoc, ← L.map_comp,
      Category.assoc, ← R.map_comp, e.inv_hom_id, L.map_id, R.map_id, Category.id_comp, Category.comp_id]⟩
  hom_inv_id := Hom.ext _ _ e.hom_inv_id
  inv_hom_id := Hom.ext _ _ e.inv_hom_id

instance : (forget L R).ReflectsIsomorphisms where
  reflects f hf := by
    letI : IsIso f.hom := hf
    exact (mkIso (asIso f.hom) f.comm).isIso_hom

def lift {C : Type*} [Category C] (F : C ⥤ A) (τ : F ⋙ L ≅ F ⋙ R) :
    C ⥤ IsoData L R where
  obj X := ⟨F.obj X, τ.app X⟩
  map f := ⟨F.map f, τ.hom.naturality f⟩
  map_id X := Hom.ext _ _ (F.map_id X)
  map_comp f g := Hom.ext _ _ (F.map_comp f g)

section Preadditive

variable [Preadditive A] [Preadditive B] [L.Additive] [R.Additive]

def homSubgroup (X Y : IsoData L R) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := { f | L.map f ≫ Y.transition.hom = X.transition.hom ≫ R.map f }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change L.map f ≫ Y.transition.hom = X.transition.hom ≫ R.map f at hf
    change L.map g ≫ Y.transition.hom = X.transition.hom ≫ R.map g at hg
    change L.map (f + g) ≫ Y.transition.hom = X.transition.hom ≫ R.map (f + g)
    rw [L.map_add, R.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  neg_mem' {f} hf := by
    change L.map f ≫ Y.transition.hom = X.transition.hom ≫ R.map f at hf
    change L.map (-f) ≫ Y.transition.hom = X.transition.hom ≫ R.map (-f)
    rw [L.map_neg, R.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hf]

def homEquiv (X Y : IsoData L R) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (IsoData L R) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp X Y Z f g h := Hom.ext _ _ (Preadditive.add_comp _ _ _ _ _ _)
  comp_add X Y Z f g h := Hom.ext _ _ (Preadditive.comp_add _ _ _ _ _ _)

instance : (forget L R).Additive where
  map_add := by intros; rfl

end Preadditive
end IsoData
end Mo498243

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
variable {L R : A ⥤ B} {C : Type*} [Category C]

noncomputable def fullyFaithfulLift (F : C ⥤ A) [F.Faithful]
    (τ : F ⋙ L ≅ F ⋙ R)
    (h : ∀ (X Y : C) (f : F.obj X ⟶ F.obj Y),
      L.map f ≫ (τ.app Y).hom = (τ.app X).hom ≫ R.map f →
      ∃ g : X ⟶ Y, F.map g = f) : (lift F τ).FullyFaithful where
  preimage {X Y} f := (h X Y f.hom f.comm).choose
  map_preimage {X Y} f := Hom.ext _ _ (h X Y f.hom f.comm).choose_spec
  preimage_map {X Y} f := F.map_injective (h X Y (F.map f) (τ.hom.naturality f)).choose_spec

end Mo498243.IsoData

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
variable {L R : A ⥤ B} {J : Type*} [Category J]

def diagramIso (S : J ⥤ IsoData L R) :
    (S ⋙ forget L R) ⋙ L ≅ (S ⋙ forget L R) ⋙ R :=
  NatIso.ofComponents (fun j => (S.obj j).transition) (fun f => (S.map f).comm)

section Limits

variable (S : J ⥤ IsoData L R) [HasLimit (S ⋙ forget L R)]
  [PreservesLimit (S ⋙ forget L R) L] [PreservesLimit (S ⋙ forget L R) R]

noncomputable abbrev limitPoint : IsoData L R where
  obj := limit (S ⋙ forget L R)
  transition :=
    preservesLimitIso L (S ⋙ forget L R) ≪≫
      HasLimit.isoOfNatIso (diagramIso S) ≪≫ (preservesLimitIso R (S ⋙ forget L R)).symm

theorem limitPoint_comp (j : J) :
    (limitPoint S).transition.hom ≫ R.map (limit.π (S ⋙ forget L R) j) =
      L.map (limit.π (S ⋙ forget L R) j) ≫ (S.obj j).transition.hom := by
  simp [limitPoint, diagramIso, Category.assoc]

noncomputable abbrev limitCone : Cone S where
  pt := limitPoint S
  π :=
    { app := fun j => ⟨limit.π (S ⋙ forget L R) j, (limitPoint_comp S j).symm⟩
      naturality := fun j k f => Hom.ext _ _ (by
        change 𝟙 _ ≫ limit.π (S ⋙ forget L R) k = (limit.π (S ⋙ forget L R) j) ≫ (S.map f).hom
        rw [Category.id_comp]
        exact (limit.w (S ⋙ forget L R) f).symm) }

noncomputable def limitConeIsLimit : IsLimit (limitCone S) where
  lift c := ⟨limit.lift (S ⋙ forget L R) ((forget L R).mapCone c), by
    apply (isLimitOfPreserves R (limit.isLimit (S ⋙ forget L R))).hom_ext
    intro j
    change _ ≫ R.map (limit.π (S ⋙ forget L R) j) =
      _ ≫ R.map (limit.π (S ⋙ forget L R) j)
    simp only [Category.assoc]
    change L.map (limit.lift (S ⋙ forget L R) ((forget L R).mapCone c)) ≫
      (limitPoint S).transition.hom ≫ _ = c.pt.transition.hom ≫
      R.map (limit.lift (S ⋙ forget L R) ((forget L R).mapCone c)) ≫ _
    rw [limitPoint_comp S j]
    simp only [← L.map_comp_assoc, ← R.map_comp, limit.lift_π]
    exact (c.π.app j).comm⟩
  fac c j := Hom.ext _ _ (limit.lift_π ((forget L R).mapCone c) j)
  uniq c m hm := Hom.ext _ _ (limit.hom_ext (fun j => by
    rw [limit.lift_π]
    exact congrArg Hom.hom (hm j)))

instance [HasLimitsOfShape J A] [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    HasLimitsOfShape J (IsoData L R) where
  has_limit S := ⟨⟨limitCone S, limitConeIsLimit S⟩⟩

instance [HasLimitsOfShape J A] [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    PreservesLimitsOfShape J (forget L R) where
  preservesLimit {S} := preservesLimit_of_preserves_limit_cone
    (limitConeIsLimit S) (limit.isLimit (S ⋙ forget L R))

end Limits
end Mo498243.IsoData

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
variable {L R : A ⥤ B} {J : Type*} [Category J]

section Colimits

variable (S : J ⥤ IsoData L R) [HasColimit (S ⋙ forget L R)]
  [PreservesColimit (S ⋙ forget L R) L] [PreservesColimit (S ⋙ forget L R) R]

noncomputable abbrev colimitPoint : IsoData L R where
  obj := colimit (S ⋙ forget L R)
  transition :=
    preservesColimitIso L (S ⋙ forget L R) ≪≫
      HasColimit.isoOfNatIso (diagramIso S) ≪≫ (preservesColimitIso R (S ⋙ forget L R)).symm

theorem colimitPoint_comp (j : J) :
    L.map (colimit.ι (S ⋙ forget L R) j) ≫ (colimitPoint S).transition.hom =
      (S.obj j).transition.hom ≫ R.map (colimit.ι (S ⋙ forget L R) j) := by
  simp [colimitPoint, diagramIso, Category.assoc]

noncomputable abbrev colimitCocone : Cocone S where
  pt := colimitPoint S
  ι :=
    { app := fun j => ⟨colimit.ι (S ⋙ forget L R) j, colimitPoint_comp S j⟩
      naturality := fun j k f => Hom.ext _ _ (by
        change (S.map f).hom ≫ colimit.ι (S ⋙ forget L R) k = colimit.ι (S ⋙ forget L R) j ≫ 𝟙 _
        rw [Category.comp_id]
        exact colimit.w (S ⋙ forget L R) f) }

noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone S) where
  desc c := ⟨colimit.desc (S ⋙ forget L R) ((forget L R).mapCocone c), by
    apply (isColimitOfPreserves L (colimit.isColimit (S ⋙ forget L R))).hom_ext
    intro j
    change L.map (colimit.ι (S ⋙ forget L R) j) ≫ _ =
      L.map (colimit.ι (S ⋙ forget L R) j) ≫ _
    change _ ≫ L.map (colimit.desc (S ⋙ forget L R) ((forget L R).mapCocone c)) ≫
      c.pt.transition.hom = _ ≫ (colimitPoint S).transition.hom ≫
      R.map (colimit.desc (S ⋙ forget L R) ((forget L R).mapCocone c))
    rw [← Category.assoc (L.map (colimit.ι (S ⋙ forget L R) j)) (colimitPoint S).transition.hom,
      colimitPoint_comp S j]
    simp only [Category.assoc, ← L.map_comp_assoc, ← R.map_comp, colimit.ι_desc]
    exact (c.ι.app j).comm⟩
  fac c j := Hom.ext _ _ (colimit.ι_desc ((forget L R).mapCocone c) j)
  uniq c m hm := Hom.ext _ _ (colimit.hom_ext (fun j => by
    rw [colimit.ι_desc]
    exact congrArg Hom.hom (hm j)))

instance [HasColimitsOfShape J A] [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    HasColimitsOfShape J (IsoData L R) where
  has_colimit S := ⟨⟨colimitCocone S, colimitCoconeIsColimit S⟩⟩

instance [HasColimitsOfShape J A] [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    PreservesColimitsOfShape J (forget L R) where
  preservesColimit {S} := preservesColimit_of_preserves_colimit_cocone
    (colimitCoconeIsColimit S) (colimit.isColimit (S ⋙ forget L R))

end Colimits
end Mo498243.IsoData

-- The IsoData definitions above were developed in the factory's earlier attempt.
namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Abelian

universe a b c d
variable {A : Type a} [Category.{b} A] [Abelian A]
variable {B : Type c} [Category.{d} B] [Abelian B]
variable {L R : A ⥤ B} [L.Additive] [R.Additive]
variable [PreservesFiniteLimits L] [PreservesFiniteLimits R]
variable [PreservesFiniteColimits L] [PreservesFiniteColimits R]

instance : HasFiniteLimits (IsoData L R) where
  out _ := inferInstance

instance : HasFiniteColimits (IsoData L R) where
  out _ := inferInstance

instance : PreservesFiniteLimits (forget L R) where
  preservesFiniteLimits _ := inferInstance

instance : PreservesFiniteColimits (forget L R) where
  preservesFiniteColimits _ := inferInstance

noncomputable instance abelian : Abelian (IsoData L R) := by
  letI : ∀ {X Y : IsoData L R} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    let e := Abelian.PreservesCoimageImageComparison.iso (forget L R) f
    have : IsIso ((forget L R).map (Abelian.coimageImageComparison f)) := by
      exact (Arrow.isIso_iff_isIso_of_isIso e.hom).2 inferInstance
    exact isIso_of_reflects_iso _ (forget L R)
  exact Abelian.ofCoimageImageComparisonIsIso

variable {C : Type*} [Category C] [Abelian C]

noncomputable def shear {U V : C} (a : V ⟶ U) : U ⊞ V ≅ U ⊞ V where
  hom := biprod.lift (biprod.desc (𝟙 U) a) biprod.snd
  inv := biprod.lift (biprod.desc (𝟙 U) (-a)) biprod.snd
  hom_inv_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [Category.assoc, biprod.lift_desc, add_comp, comp_add]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [Category.assoc, biprod.lift_desc, add_comp, comp_add]

noncomputable def upper {U V U' V' : C} (e : U ≅ U') (g : V ≅ V')
    (a : V ⟶ U') : U ⊞ V ≅ U' ⊞ V' :=
  shear (a ≫ e.inv) ≪≫ biprod.mapIso e g

@[simp]
theorem upper_fst {U V U' V' : C} (e : U ≅ U') (g : V ≅ V')
    (a : V ⟶ U') : (upper e g a).hom ≫ biprod.fst = biprod.desc e.hom a := by
  apply biprod.hom_ext' <;> simp [upper, shear, Category.assoc]

@[simp]
theorem upper_snd {U V U' V' : C} (e : U ≅ U') (g : V ≅ V')
    (a : V ⟶ U') : (upper e g a).hom ≫ biprod.snd = biprod.snd ≫ g.hom := by
  simp [upper, shear, Category.assoc]

@[simp]
theorem inl_upper {U V U' V' : C} (e : U ≅ U') (g : V ≅ V')
    (a : V ⟶ U') : biprod.inl ≫ (upper e g a).hom = e.hom ≫ biprod.inl := by
  apply biprod.hom_ext <;> simp [Category.assoc]

end Mo498243.IsoData

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Abelian

universe a b c d
variable {A : Type a} [Category.{b} A] [Abelian A]
variable {B : Type c} [Category.{d} B] [Abelian B]
variable {L R : A ⥤ B} [L.Additive] [R.Additive]
variable [PreservesFiniteLimits L] [PreservesFiniteLimits R]
variable [PreservesFiniteColimits L] [PreservesFiniteColimits R]

@[simp]
theorem inr_upper {U V U' V' : B} (e : U ≅ U') (g : V ≅ V')
    (a : V ⟶ U') : biprod.inr ≫ (upper e g a).hom =
      a ≫ biprod.inl + g.hom ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp [Category.assoc]

local instance (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] :
    PreservesBinaryBiproducts F :=
  preservesBinaryBiproducts_of_preservesBinaryProducts F

variable (S : ShortComplex (IsoData L R))
variable (spl : (S.map (forget L R)).Splitting)
variable {U : IsoData L R} (p : U ⟶ S.X₁)
variable (sec : S.X₁.obj ⟶ U.obj) (hs : sec ≫ p.hom = 𝟙 _)

noncomputable def liftedOffDiagonal :
    L.obj S.X₃.obj ⟶ R.obj U.obj :=
  L.map spl.s ≫ S.X₂.transition.hom ≫ R.map spl.r ≫ R.map sec

noncomputable abbrev liftedMiddle : IsoData L R where
  obj := U.obj ⊞ S.X₃.obj
  transition := L.mapBiprod _ _ ≪≫
    upper U.transition S.X₃.transition (liftedOffDiagonal S spl sec) ≪≫
    (R.mapBiprod _ _).symm

@[simp]
theorem map_inl_comparison (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (X Y : A) :
    F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ (F.mapBiprod X Y).hom = biprod.inl := by
  rw [Functor.mapBiprod_hom]
  apply biprod.hom_ext
  · rw [Category.assoc]
    erw [biprod.lift_fst, ← F.map_comp, biprod.inl_fst, F.map_id, biprod.inl_fst]
  · rw [Category.assoc]
    erw [biprod.lift_snd, ← F.map_comp, biprod.inl_snd, F.map_zero, biprod.inl_snd]

@[simp]
theorem comparison_inv_map_snd (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (X Y : A) :
    (F.mapBiprod X Y).inv ≫ F.map (biprod.snd : X ⊞ Y ⟶ Y) = biprod.snd := by
  rw [Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · rw [← Category.assoc]
    erw [biprod.inl_desc, ← F.map_comp, biprod.inl_snd, F.map_zero, biprod.inl_snd]
  · rw [← Category.assoc]
    erw [biprod.inr_desc, ← F.map_comp, biprod.inr_snd, F.map_id, biprod.inr_snd]

noncomputable def liftedInclusion : U ⟶ liftedMiddle S spl sec where
  hom := biprod.inl
  comm := by
    change L.map biprod.inl ≫ ((L.mapBiprod U.obj S.X₃.obj).hom ≫
      (upper U.transition S.X₃.transition (liftedOffDiagonal S spl sec)).hom ≫
      (R.mapBiprod U.obj S.X₃.obj).inv) = U.transition.hom ≫ R.map biprod.inl
    rw [reassoc_of% (map_inl_comparison L _ _), reassoc_of% (inl_upper _ _ _)]
    rw [Functor.mapBiprod_inv]
    erw [biprod.inl_desc]

noncomputable def liftedProjection : liftedMiddle S spl sec ⟶ S.X₃ where
  hom := biprod.snd
  comm := by
    change L.map biprod.snd ≫ S.X₃.transition.hom =
      ((L.mapBiprod U.obj S.X₃.obj).hom ≫
      (upper U.transition S.X₃.transition (liftedOffDiagonal S spl sec)).hom ≫
      (R.mapBiprod U.obj S.X₃.obj).inv) ≫ R.map biprod.snd
    simp only [Category.assoc, comparison_inv_map_snd, upper_snd]
    rw [Functor.mapBiprod_hom, ← Category.assoc]
    erw [biprod.lift_snd]

noncomputable def liftedComplex : ShortComplex (IsoData L R) :=
  ShortComplex.mk (liftedInclusion S spl sec) (liftedProjection S spl sec) (by
    apply Hom.ext
    change (biprod.inl : U.obj ⟶ U.obj ⊞ S.X₃.obj) ≫ biprod.snd = 0
    simp)

theorem liftedComplex_shortExact : (liftedComplex S spl sec).ShortExact := by
  apply ShortExact.reflects_shortExact_of_faithful (forget L R)
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct U.obj S.X₃.obj).shortExact

noncomputable def liftedComparison (hs : sec ≫ p.hom = 𝟙 _) : liftedMiddle S spl sec ⟶ S.X₂ where
  hom := biprod.desc (p.hom ≫ S.f.hom) spl.s
  comm := by
    let s : S.X₃.obj ⟶ S.X₂.obj := spl.s
    let x := p.hom ≫ S.f.hom
    let l := L.mapBiprod U.obj S.X₃.obj
    let r := R.mapBiprod U.obj S.X₃.obj
    let e := upper U.transition S.X₃.transition (liftedOffDiagonal S spl sec)
    change L.map (biprod.desc x s) ≫ S.X₂.transition.hom =
      (l.hom ≫ e.hom ≫ r.inv) ≫ R.map (biprod.desc x s)
    apply (cancel_epi l.inv).mp
    have hl : l.inv ≫ L.map (biprod.desc x s) = biprod.desc (L.map x) (L.map s) :=
      biprod.mapBiprod_inv_map_desc L _ _ x s
    have hr : r.inv ≫ R.map (biprod.desc x s) = biprod.desc (R.map x) (R.map s) :=
      biprod.mapBiprod_inv_map_desc R _ _ x s
    rw [Category.assoc l.hom, Category.assoc e.hom, hr, Iso.inv_hom_id_assoc,
      ← Category.assoc l.inv, hl]
    dsimp only [x, e]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, reassoc_of% (inl_upper _ _ _)]
      rw [biprod.inl_desc, L.map_comp, Category.assoc, S.f.comm, reassoc_of% p.comm,
        ← Category.assoc U.transition.hom, Category.assoc U.transition.hom, R.map_comp]
    · simp only [biprod.inr_desc_assoc, reassoc_of% (inr_upper _ _ _), add_comp,
        Category.assoc, biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc,
        liftedOffDiagonal]
      have hsec : R.map sec ≫ R.map (p.hom ≫ S.f.hom) = R.map S.f.hom := by
        rw [← R.map_comp, ← Category.assoc, hs, Category.id_comp]
      let z : S.X₂.obj ⟶ S.X₁.obj := spl.r
      change L.map s ≫ S.X₂.transition.hom =
        L.map s ≫ ((S.X₂.transition.hom ≫ R.map z ≫ R.map sec) ≫
          R.map (p.hom ≫ S.f.hom)) + S.X₃.transition.hom ≫ R.map s
      simp only [Category.assoc, hsec]
      have hq : L.map s ≫ S.X₂.transition.hom ≫ R.map S.g.hom =
          S.X₃.transition.hom := by
        rw [← S.g.comm, ← L.map_comp_assoc]
        have h : s ≫ S.g.hom = 𝟙 _ := spl.s_g
        rw [h, L.map_id, Category.id_comp]
      conv_rhs => rw [← hq]
      have hid : R.map z ≫ R.map S.f.hom + R.map S.g.hom ≫ R.map s =
          𝟙 (R.obj S.X₂.obj) := by
        rw [← R.map_comp, ← R.map_comp, ← R.map_add]
        have h : z ≫ S.f.hom + S.g.hom ≫ s = 𝟙 _ := spl.id
        rw [h, R.map_id]
      rw [Category.assoc (L.map s), Category.assoc S.X₂.transition.hom]
      simp only [Category.assoc, ← comp_add, hid, Category.comp_id]

noncomputable def liftedComplexMap (hs : sec ≫ p.hom = 𝟙 _) :
    liftedComplex S spl sec ⟶ S where
  τ₁ := p
  τ₂ := liftedComparison S spl p sec hs
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply Hom.ext
    let s : S.X₃.obj ⟶ S.X₂.obj := spl.s
    symm
    change (biprod.inl : U.obj ⟶ U.obj ⊞ S.X₃.obj) ≫ biprod.desc (p.hom ≫ S.f.hom) s =
      p.hom ≫ S.f.hom
    exact biprod.inl_desc _ _
  comm₂₃ := by
    apply Hom.ext
    let s : S.X₃.obj ⟶ S.X₂.obj := spl.s
    change biprod.desc (p.hom ≫ S.f.hom) s ≫ S.g.hom = biprod.snd ≫ 𝟙 _
    have hz : S.f.hom ≫ S.g.hom = 0 := congrArg Hom.hom S.zero
    have hg : s ≫ S.g.hom = 𝟙 _ := spl.s_g
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, hz, comp_zero, biprod.inl_snd_assoc, zero_comp]
    · rw [biprod.inr_desc_assoc, hg, biprod.inr_snd_assoc]

include spl sec hs in
theorem extClass_lifts_of_split_underlying [HasExt (IsoData L R)] (hS : S.ShortExact) :
    ∃ a : Ext S.X₃ U 1, a.comp (Ext.mk₀ p) (add_zero 1) = hS.extClass
    := by
  exact ⟨(liftedComplex_shortExact S spl sec).extClass, by
    have h := ShortComplex.ShortExact.extClass_naturality
      (liftedComplex_shortExact S spl sec) hS (liftedComplexMap S spl p sec hs)
    change (liftedComplex_shortExact S spl sec).extClass.comp (Ext.mk₀ p) (add_zero 1) =
      (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) at h
    rw [Ext.mk₀_id_comp] at h
    exact h⟩

end Mo498243.IsoData

namespace Mo498243

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory HomologicalComplex

universe a b c
variable {C : Type a} [Category.{b} C] [Abelian C]

-- The truncation and degree-zero comparison adapt the argument of
-- Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives (Apache-2.0).
theorem effaceDerived [HasDerivedCategory.{c} C] {X : C}
    {L : CochainComplex C ℤ} {i j : ℤ} (hji : j < i) [L.IsStrictlyLE j]
    (e : Q.obj ((single C (ComplexShape.up ℤ) i).obj X) ⟶ Q.obj L) :
    ∃ (E : C) (p : E ⟶ X), Epi p ∧
      Q.map ((single C (ComplexShape.up ℤ) i).map p) ≫ e = 0 := by
  obtain ⟨K, hK, π, hπ, g, hg⟩ := right_fac_of_isStrictlyLE e i
  letI := hK
  letI := hπ
  haveI : QuasiIso π := (isIso_Q_map_iff_quasiIso C π).mp hπ
  let E := K.X i
  let p : E ⟶ X := π.f i ≫ (singleObjXSelf (ComplexShape.up ℤ) i X).hom
  let u := K.iCyclesIso i (i + 1) (by simp)
    ((K.isZero_of_isStrictlyLE i (i + 1) (by simp)).eq_of_tgt _ _)
  let α := u.inv ≫ K.homologyπ i ≫ homologyMap π i ≫
    (singleObjHomologySelfIso _ _ _).hom
  have hα : π.f i = α ≫ (singleObjXSelf (ComplexShape.up ℤ) i X).inv := by
    rw [← cancel_epi u.hom]
    change u.hom ≫ π.f i = u.hom ≫
      (u.inv ≫ homologyπ K i ≫ homologyMap π i ≫
        (singleObjHomologySelfIso _ _ _).hom) ≫ _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change K.iCycles i ≫ π.f i = _
    rw [homologyπ_naturality_assoc]
    rw [homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc, ← cyclesMap_i]
  have hp : Epi p := by
    have hh : p = α := by
      change π.f i ≫ _ = α
      rw [hα, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hh]
    dsimp [α]
    infer_instance
  let v : (single C (ComplexShape.up ℤ) i).obj E ⟶ K :=
    mkHomFromSingle (𝟙 E) (by
      intro k hk
      have hk' : i + 1 = k := hk
      subst k
      exact (K.isZero_of_isStrictlyLE i (i + 1) (by simp)).eq_of_tgt _ _)
  have hv : v ≫ π = (single C (ComplexShape.up ℤ) i).map p := by
    apply from_single_hom_ext
    change (mkHomFromSingle _ _ ≫ π).f i =
      ((single C (ComplexShape.up ℤ) i).map p).f i
    rw [comp_f, mkHomFromSingle_f, Category.comp_id, single_map_f_self]
    change _ = _ ≫ (π.f i ≫ (singleObjXSelf (ComplexShape.up ℤ) i X).hom) ≫ _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hz : v ≫ g = 0 := by
    apply from_single_hom_ext
    exact (L.isZero_of_isStrictlyLE j i hji).eq_of_tgt _ _
  refine ⟨E, p, hp, ?_⟩
  rw [← hv, hg, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp,
    hz, Q.map_zero]

open CategoryTheory.Pretriangulated in
theorem effaceExt [HasExt.{c} C] {X Y : C} {n : ℕ} (hn : 0 < n) (e : Ext X Y n) :
    ∃ (E : C) (p : E ⟶ X), Epi p ∧ (Ext.mk₀ p).comp e (zero_add n) = 0 := by
  letI := HasDerivedCategory.standard C
  let t := ((DerivedCategory.singleFunctors C).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (by omega)).hom.app Y
  have ht : 0 > -(n : ℤ) := by omega
  obtain ⟨E, p, hp, h⟩ := effaceDerived
    (L := (CochainComplex.singleFunctor C (-(n : ℤ))).obj Y) (i := 0)
    ht (e.hom ≫ t)
  refine ⟨E, p, hp, ?_⟩
  apply Ext.homEquiv.injective
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.zero_hom]
  apply (cancel_mono t).mp
  rw [Category.assoc, Limits.zero_comp]
  exact h

end Mo498243

namespace Mo498243

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe a b c
variable {C : Type a} [Category.{b} C] [Abelian C]

theorem kernelSequence_shortExact {P X : C} (p : P ⟶ X) [Epi p] :
    (ShortComplex.kernelSequence p).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance
    (show Epi p from inferInstance)

theorem hereditary_of_lifted_classes [HasExt.{c} C]
    (hc : ∀ (S : ShortComplex C) (hS : S.ShortExact) (Z : C) (p : Z ⟶ S.X₁),
      Epi p → ∃ b : Ext S.X₃ Z 1, b.comp (Ext.mk₀ p) (add_zero 1) = hS.extClass) :
    OMA.S_mo_498243.IsHereditary C := by
  intro X
  apply HasProjectiveDimensionLT.mk
  intro n hn Y e
  have vanish (m : ℕ) : ∀ (P T : C) (a : Ext P T (m + 2)), a = 0 := by
    induction m with
    | zero =>
      intro P T a
      obtain ⟨E, p, hp, h⟩ := effaceExt (by decide : 0 < 0 + 2) a
      let S := ShortComplex.kernelSequence p
      let hS := kernelSequence_shortExact p
      change (Ext.mk₀ S.g).comp a (zero_add (0 + 2)) = 0 at h
      obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₃ hS T a h (n₀ := 1) rfl
      obtain ⟨F, q, hq, k⟩ := effaceExt (by decide : 0 < 1) b
      obtain ⟨u, hu⟩ := hc S hS F q hq
      rw [← hu, Ext.comp_assoc_of_second_deg_zero, k, Ext.comp_zero]
      rfl
    | succ m ih =>
      intro P T a
      obtain ⟨E, p, hp, h⟩ := effaceExt (by omega : 0 < (m + 1) + 2) a
      let S := ShortComplex.kernelSequence p
      let hS := kernelSequence_shortExact p
      change (Ext.mk₀ S.g).comp a (zero_add ((m + 1) + 2)) = 0 at h
      obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₃ hS T a h (n₀ := m + 2) (by omega)
      rw [ih S.X₁ T b, Ext.comp_zero]
      rfl
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst n
  exact vanish m X Y e

end Mo498243

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe a b c d
variable {A : Type a} [Category.{b} A] [Abelian A]
variable {B : Type c} [Category.{d} B] [Abelian B]
variable {L R : A ⥤ B} [L.Additive] [R.Additive]
variable [PreservesFiniteLimits L] [PreservesFiniteLimits R]
variable [PreservesFiniteColimits L] [PreservesFiniteColimits R]

theorem hereditary (hA : ∀ X : A, Projective X) :
    OMA.S_mo_498243.IsHereditary (IsoData L R) := by
  letI := HasExt.standard (IsoData L R)
  apply Mo498243.hereditary_of_lifted_classes
  intro S hS U p hp
  let hS₀ := hS.map_of_exact (forget L R)
  letI := hA S.X₃.obj
  let spl : (S.map (forget L R)).Splitting := hS₀.splittingOfProjective
  letI := hA S.X₁.obj
  haveI : Epi ((forget L R).map p) := (forget L R).map_epi p
  let sec := Projective.factorThru (𝟙 S.X₁.obj) ((forget L R).map p)
  have hs : sec ≫ p.hom = 𝟙 S.X₁.obj :=
    Projective.factorThru_comp (𝟙 S.X₁.obj) ((forget L R).map p)
  exact extClass_lifts_of_split_underlying S spl p sec hs hS

theorem finiteVectorProjective (K : Type a) [Field K] (V : FGModuleCat.{b} K) :
    Projective V := by
  constructor
  intro E X f p hp
  let J := forget₂ (FGModuleCat.{b} K) (ModuleCat.{b} K)
  haveI : Epi (J.map p) := J.map_epi p
  have hs : Function.Surjective p.hom.hom := (ModuleCat.epi_iff_surjective (J.map p)).mp inferInstance
  obtain ⟨s, hs⟩ := p.hom.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨FGModuleCat.ofHom (s.comp f.hom.hom), ?_⟩
  apply FGModuleCat.hom_ext
  change p.hom.hom.comp (s.comp f.hom.hom) = f.hom.hom
  rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]

theorem hereditaryOverField {K : Type a} [Field K]
    (L R : FGModuleCat.{b} K ⥤ B) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteLimits R]
    [PreservesFiniteColimits L] [PreservesFiniteColimits R] :
    OMA.S_mo_498243.IsHereditary (IsoData L R) :=
  hereditary (finiteVectorProjective K)

end Mo498243.IsoData

open scoped TensorProduct

namespace Mo498243

universe a b c
variable {k : Type a} {K : Type b} [Field k] [Field K] [Algebra k K]

theorem tensorScalarEqualizer {x : K} :
    (x ⊗ₜ[k] (1 : K)) = (1 ⊗ₜ[k] x) ↔ x ∈ Set.range (algebraMap k K) := by
  constructor
  · intro h
    let i := Algebra.linearMap k K
    have hi : Function.Injective i := RingHom.injective (algebraMap k K)
    obtain ⟨f, hf⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have h₁ : f (1 : K) = 1 := by
      have h := DFunLike.congr_fun hf (1 : k)
      simpa [i] using h
    have h' := congrArg (fun y : K ⊗[k] K =>
      TensorProduct.lid k K (TensorProduct.map f (LinearMap.id : K →ₗ[k] K) y)) h
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      h₁, one_smul, Algebra.smul_def, mul_one, map_one, one_mul] at h'
    exact ⟨f x, h'⟩
  · rintro ⟨a, rfl⟩
    simpa [Algebra.smul_def] using TensorProduct.smul_tmul a (1 : K) (1 : K)

theorem scalarEqualizerUnderInjection {T : Type c}
    (j : K ⊗[k] K → T) (hj : Function.Injective j) {x : K} :
    j (x ⊗ₜ[k] (1 : K)) = j (1 ⊗ₜ[k] x) ↔ x ∈ Set.range (algebraMap k K) :=
  ⟨fun h => tensorScalarEqualizer.mp (hj h),
    fun h => congrArg j (tensorScalarEqualizer.mpr h)⟩

end Mo498243

namespace Mo498243

open CategoryTheory CategoryTheory.Limits

universe a
variable (K : Type a) [Field K]

abbrev rankVectObj (n : ULift.{a} ℕ) : FGModuleCat.{a} K :=
  FGModuleCat.of K (Fin n.down → K)

abbrev RankVect := InducedCategory (FGModuleCat.{a} K) (rankVectObj K)

abbrev rankVectInclusion : RankVect K ⥤ FGModuleCat.{a} K :=
  inducedFunctor (rankVectObj K)

instance : (rankVectInclusion K).EssSurj where
  mem_essImage V := by
    let n : ULift.{a} ℕ := ⟨Module.finrank K V⟩
    refine ⟨n, ⟨?_⟩⟩
    let e : (Fin n.down → K) ≃ₗ[K] V :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
    exact e.toFGModuleCatIso

instance : (rankVectInclusion K).IsEquivalence where

instance : HasFiniteLimits (RankVect K) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence (rankVectInclusion K)

noncomputable instance : Abelian (RankVect K) :=
  abelianOfEquivalence (rankVectInclusion K)

end Mo498243

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits

universe a c d
variable {K : Type a} [Field K] {B : Type c} [Category.{d} B] [Abelian B]

theorem hereditaryOverRankVect
    (L R : RankVect K ⥤ B) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteLimits R]
    [PreservesFiniteColimits L] [PreservesFiniteColimits R] :
    OMA.S_mo_498243.IsHereditary (IsoData L R) :=
  hereditary (fun X => (rankVectInclusion K).projective_of_map_projective
    (finiteVectorProjective K ((rankVectInclusion K).obj X)))

end Mo498243.IsoData


open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Mo498243.S140

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- A pair of maps preserving evaluation and coevaluation is invertible. -/
noncomputable def isoOfPreservesPairing {X Y X' Y' : D}
    [ExactPairing X Y] [ExactPairing X' Y'] (f : X ⟶ X') (g : Y ⟶ Y')
    (he : (g ⊗ₘ f) ≫ ε_ X' Y' = ε_ X Y)
    (hc : η_ X Y ≫ (f ⊗ₘ g) = η_ X' Y') :
    X ≅ X' where
  hom := f
  inv := (λ_ X').inv ≫ η_ X Y ▷ X' ≫ (α_ X Y X').hom ≫
    X ◁ (g ▷ X' ≫ ε_ X' Y') ≫ (ρ_ X).hom
  hom_inv_id := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc (η_ X Y) f,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← tensorHom_def'_assoc, he, evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← rightUnitor_naturality, whisker_exchange_assoc f,
      ← associator_naturality_left_assoc, whiskerLeft_comp, Category.assoc,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, ← tensorHom_def, hc, evaluation_coevaluation_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The pairing induced by a strong monoidal functor. -/
noncomputable def pairingMap (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg
      (fun m => F.obj Y ◁ ε F ≫ μ F Y (𝟙_ C) ≫ F.map m ≫ δ F (𝟙_ C) Y ≫ η F ▷ F.obj Y)
      (coevaluation_evaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv,
      Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
    convert h using 1
    · simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    · rw [← whiskerLeft_comp_assoc, Functor.Monoidal.ε_η, whiskerLeft_id,
        Category.id_comp, ← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight,
        Category.comp_id]
  evaluation_coevaluation' := by
    have h := congrArg
      (fun m => ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map m ≫ δ F X (𝟙_ C) ≫ F.obj X ◁ η F)
      (evaluation_coevaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv,
      Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
    convert h using 1
    · simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    · rw [← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight,
        Category.id_comp, ← whiskerLeft_comp, Functor.Monoidal.ε_η, whiskerLeft_id,
        Category.comp_id]

noncomputable def isoOfMonoidalNat (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
    (τ : F ⟶ G) [τ.IsMonoidal] [RightRigidCategory C] (X : C) : F.obj X ≅ G.obj X := by
  let Y := HasRightDual.rightDual X
  letI := pairingMap F X Y
  letI := pairingMap G X Y
  refine isoOfPreservesPairing (τ.app X) (τ.app Y) ?_ ?_
  · change (τ.app Y ⊗ₘ τ.app X) ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc]
    have h : τ.app (𝟙_ C) ≫ η G = η F := by
      rw [← cancel_epi (ε F), ← Category.assoc, NatTrans.IsMonoidal.unit, Functor.Monoidal.ε_η,
        Functor.Monoidal.ε_η]
    rw [h]
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (τ.app X ⊗ₘ τ.app Y) =
      ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    have h : δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
      rw [← cancel_epi (μ F X Y), Functor.Monoidal.μ_δ_assoc, ← Category.assoc,
        NatTrans.IsMonoidal.tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [Category.assoc, Category.assoc, h, τ.naturality_assoc,
      ← NatTrans.IsMonoidal.unit (τ := τ), Category.assoc]

section DualPair
variable {X Y X' Y' : D} [ExactPairing X Y] [ExactPairing X' Y']

noncomputable def mateIso (e : X ≅ X') : Y ≅ Y' :=
  letI : HasRightDual X := ⟨Y⟩
  letI : HasRightDual X' := ⟨Y'⟩
  { hom := rightAdjointMate e.inv
    inv := rightAdjointMate e.hom
    hom_inv_id := by
      rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
      rfl
    inv_hom_id := by
      rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
      rfl }

theorem mateIso_eval (e : X ≅ X') :
    ((mateIso e).hom ⊗ₘ e.hom) ≫ ε_ X' Y' = ε_ X Y := by
  letI : HasRightDual X := ⟨Y⟩
  letI : HasRightDual X' := ⟨Y'⟩
  change (rightAdjointMate e.inv ⊗ₘ e.hom) ≫ ε_ X' Y' = ε_ X Y
  have h := rightAdjointMate_comp_evaluation e.inv
  change rightAdjointMate e.inv ▷ X' ≫ ε_ X' Y' = Y ◁ e.inv ≫ ε_ X Y at h
  rw [tensorHom_def', Category.assoc, h]
  erw [← whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id, Category.id_comp]

theorem mateIso_coeval (e : X ≅ X') :
    η_ X Y ≫ (e.hom ⊗ₘ (mateIso e).hom) = η_ X' Y' := by
  letI : HasRightDual X := ⟨Y⟩
  letI : HasRightDual X' := ⟨Y'⟩
  change η_ X Y ≫ (e.hom ⊗ₘ rightAdjointMate e.inv) = η_ X' Y'
  have h := coevaluation_comp_rightAdjointMate e.inv
  change η_ X Y ≫ X ◁ rightAdjointMate e.inv = η_ X' Y' ≫ e.inv ▷ Y' at h
  rw [tensorHom_def', ← Category.assoc, h, Category.assoc]
  erw [← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Category.comp_id]

end DualPair

end Mo498243.S140




namespace Mo498243.IsoData

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Category

variable {A B : Type*} [Category A] [Category B] [MonoidalCategory A] [MonoidalCategory B]
variable (L R : A ⥤ B) [L.Monoidal] [R.Monoidal]

noncomputable abbrev tensorObj (X Y : IsoData L R) : IsoData L R where
  obj := X.obj ⊗ Y.obj
  transition := (Functor.Monoidal.μIso L X.obj Y.obj).symm ≪≫
    (X.transition ⊗ᵢ Y.transition) ≪≫ Functor.Monoidal.μIso R X.obj Y.obj

theorem tensor_transition (X Y : IsoData L R) :
    (tensorObj L R X Y).transition.hom =
      δ L X.obj Y.obj ≫ (X.transition.hom ⊗ₘ Y.transition.hom) ≫ μ R X.obj Y.obj := rfl

noncomputable abbrev tensorMap {X X' Y Y' : IsoData L R} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj L R X Y ⟶ tensorObj L R X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm := by
    rw [tensor_transition, tensor_transition, Category.assoc, ← δ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, f.comm, g.comm, ← tensorHom_comp_tensorHom_assoc,
      μ_natural, Category.assoc]

noncomputable abbrev unitObj : IsoData L R where
  obj := 𝟙_ A
  transition := (Functor.Monoidal.εIso L).symm ≪≫ Functor.Monoidal.εIso R

theorem unit_transition :
    (unitObj L R).transition.hom = η L ≫ ε R := rfl

noncomputable abbrev leftIso (X : IsoData L R) : tensorObj L R (unitObj L R) X ≅ X := by
  refine mkIso (λ_ X.obj) ?_
  rw [tensor_transition, unit_transition, Functor.Monoidal.map_leftUnitor L,
    Category.assoc, Category.assoc]
  have h : ((η L ≫ ε R) ⊗ₘ X.transition.hom) =
      η L ▷ L.obj X.obj ≫ (ε R ⊗ₘ X.transition.hom) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h]
  simp only [Category.assoc]
  rw [ε_tensorHom_comp_μ_assoc,
    ← R.map_comp, Iso.inv_hom_id, R.map_id, Category.comp_id, leftUnitor_naturality]

noncomputable abbrev rightIso (X : IsoData L R) : tensorObj L R X (unitObj L R) ≅ X := by
  refine mkIso (ρ_ X.obj) ?_
  rw [tensor_transition, unit_transition, Functor.Monoidal.map_rightUnitor L,
    Category.assoc, Category.assoc]
  have h : (X.transition.hom ⊗ₘ (η L ≫ ε R)) =
      L.obj X.obj ◁ η L ≫ (X.transition.hom ⊗ₘ ε R) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h]
  simp only [Category.assoc]
  rw [tensorHom_ε_comp_μ_assoc,
    ← R.map_comp, Iso.inv_hom_id, R.map_id, Category.comp_id, rightUnitor_naturality]

noncomputable abbrev assocIso (X Y Z : IsoData L R) :
    tensorObj L R (tensorObj L R X Y) Z ≅ tensorObj L R X (tensorObj L R Y Z) := by
  refine mkIso (α_ X.obj Y.obj Z.obj) ?_
  have hl :
      ((tensorObj L R X Y).transition.hom ⊗ₘ Z.transition.hom) =
      δ L X.obj Y.obj ▷ L.obj Z.obj ≫
        ((X.transition.hom ⊗ₘ Y.transition.hom) ⊗ₘ Z.transition.hom) ≫
        μ R X.obj Y.obj ▷ R.obj Z.obj := by
    rw [tensor_transition]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.assoc]
  have hr :
      (X.transition.hom ⊗ₘ (tensorObj L R Y Z).transition.hom) =
      L.obj X.obj ◁ δ L Y.obj Z.obj ≫
        (X.transition.hom ⊗ₘ (Y.transition.hom ⊗ₘ Z.transition.hom)) ≫
        R.obj X.obj ◁ μ R Y.obj Z.obj := by
    rw [tensor_transition]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.assoc]
  rw [tensor_transition L R X (tensorObj L R Y Z),
    tensor_transition L R (tensorObj L R X Y) Z, hl, hr]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc, ← associator_naturality_assoc,
    Functor.LaxMonoidal.associativity]

noncomputable instance tensorStruct : MonoidalCategoryStruct (IsoData L R) where
  tensorObj := tensorObj L R
  tensorHom := tensorMap L R
  whiskerLeft X _ _ f := tensorMap L R (𝟙 X) f
  whiskerRight f Y := tensorMap L R f (𝟙 Y)
  tensorUnit := unitObj L R
  associator := assocIso L R
  leftUnitor := leftIso L R
  rightUnitor := rightIso L R

noncomputable def inducingData : Monoidal.InducingFunctorData (forget L R) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X {Y Y'} f := by
    change 𝟙 X.obj ⊗ₘ f.hom = _
    simp [id_tensorHom]
    exact (Category.id_comp (X.obj ◁ f.hom)).symm
  whiskerRight_eq {X X'} f Y := by
    change f.hom ⊗ₘ 𝟙 Y.obj = _
    simp [tensorHom_id]
    exact (Category.id_comp (f.hom ▷ Y.obj)).symm
  tensorHom_eq {X X' Y Y'} f g := by
    change f.hom ⊗ₘ g.hom = _
    simp
    exact (Category.id_comp (f.hom ⊗ₘ g.hom)).symm
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = _
    simp [tensorIso_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = _
    simp [tensorIso_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = _
    simp [tensorIso_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]

noncomputable instance tensorCategory : MonoidalCategory (IsoData L R) :=
  letI := tensorStruct L R
  Monoidal.induced (forget L R) (inducingData L R)

noncomputable instance forgetMonoidal : (forget L R).Monoidal :=
  letI := tensorStruct L R
  Monoidal.fromInducedMonoidal (forget L R) (inducingData L R)

end Mo498243.IsoData



namespace Mo498243.IsoData

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B : Type*} [Category A] [Category B]
  [MonoidalCategory A] [MonoidalCategory B]
variable (L R : A ⥤ B)

section Braiding
variable [BraidedCategory A] [BraidedCategory B] [L.Braided] [R.Braided]

noncomputable def braidIso (X Y : IsoData L R) : X ⊗ Y ≅ Y ⊗ X := by
  refine mkIso (β_ X.obj Y.obj) ?_
  change L.map (β_ X.obj Y.obj).hom ≫ (tensorObj L R Y X).transition.hom =
    (tensorObj L R X Y).transition.hom ≫ R.map (β_ X.obj Y.obj).hom
  rw [tensor_transition, tensor_transition, Functor.map_braiding L, Functor.map_braiding R]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [braiding_naturality_assoc]

noncomputable instance braidedIsoData : BraidedCategory (IsoData L R) :=
  BraidedCategory.ofFaithful (forget L R) (braidIso L R) (by
    intro X Y
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp)

noncomputable instance forgetBraided : (forget L R).Braided where
  __ := forgetMonoidal L R
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

end Braiding

section Symmetry
variable [SymmetricCategory A] [BraidedCategory B] [L.Braided] [R.Braided]

noncomputable instance symmetricIsoData : SymmetricCategory (IsoData L R) :=
  SymmetricCategory.ofFaithful (forget L R)

end Symmetry

section Rigidity

variable [L.Monoidal] [R.Monoidal] [RightRigidCategory A]

noncomputable def dualObj (X : IsoData L R) : IsoData L R where
  obj := X.objᘁ
  transition := @Mo498243.S140.mateIso _ _ _ _ _ _ _
    (Mo498243.S140.pairingMap L X.obj X.objᘁ)
    (Mo498243.S140.pairingMap R X.obj X.objᘁ)
    X.transition

theorem dualObj_eval (X : IsoData L R) :
    L.map (ε_ X.obj X.objᘁ) ≫ (unitObj L R).transition.hom =
      (tensorObj L R (dualObj L R X) X).transition.hom ≫ R.map (ε_ X.obj X.objᘁ) := by
  letI := Mo498243.S140.pairingMap L X.obj X.objᘁ
  letI := Mo498243.S140.pairingMap R X.obj X.objᘁ
  have h := Mo498243.S140.mateIso_eval (Y := L.obj X.objᘁ) (Y' := R.obj X.objᘁ) X.transition
  change ((dualObj L R X).transition.hom ⊗ₘ X.transition.hom) ≫
    (μ R X.objᘁ X.obj ≫ R.map (ε_ X.obj X.objᘁ) ≫ η R) =
    μ L X.objᘁ X.obj ≫ L.map (ε_ X.obj X.objᘁ) ≫ η L at h
  have he := congrArg (fun m => δ L X.objᘁ X.obj ≫ m ≫ ε R) h
  rw [tensor_transition, unit_transition]
  simpa only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.η_ε,
    Functor.Monoidal.η_ε_assoc, Category.comp_id, dualObj] using he.symm

theorem dualObj_coeval (X : IsoData L R) :
    L.map (η_ X.obj X.objᘁ) ≫ (tensorObj L R X (dualObj L R X)).transition.hom =
      (unitObj L R).transition.hom ≫ R.map (η_ X.obj X.objᘁ) := by
  letI := Mo498243.S140.pairingMap L X.obj X.objᘁ
  letI := Mo498243.S140.pairingMap R X.obj X.objᘁ
  have h := Mo498243.S140.mateIso_coeval (Y := L.obj X.objᘁ) (Y' := R.obj X.objᘁ) X.transition
  change (ε L ≫ L.map (η_ X.obj X.objᘁ) ≫ δ L X.obj X.objᘁ) ≫
    (X.transition.hom ⊗ₘ (dualObj L R X).transition.hom) =
    ε R ≫ R.map (η_ X.obj X.objᘁ) ≫ δ R X.obj X.objᘁ at h
  have he := congrArg (fun m => η L ≫ m ≫ μ R X.obj X.objᘁ) h
  rw [tensor_transition, unit_transition]
  simpa only [Category.assoc, Functor.Monoidal.δ_μ, Functor.Monoidal.η_ε_assoc,
    Category.comp_id, dualObj] using he

noncomputable instance rightRigidIsoData : RightRigidCategory (IsoData L R) where
  rightDual X :=
    { rightDual := dualObj L R X
      exact := by
        letI : ExactPairing ((forget L R).obj X) ((forget L R).obj (dualObj L R X)) := by
          change ExactPairing X.obj X.objᘁ
          infer_instance
        exact ExactPairing.ofFaithful (forget L R)
          ⟨ε_ X.obj X.objᘁ, dualObj_eval L R X⟩
          ⟨η_ X.obj X.objᘁ, dualObj_coeval L R X⟩
          (by change ε_ X.obj X.objᘁ = 𝟙 _ ≫ ε_ X.obj X.objᘁ ≫ 𝟙 _; simp)
          (by change η_ X.obj X.objᘁ = 𝟙 _ ≫ η_ X.obj X.objᘁ ≫ 𝟙 _; simp) }

end Rigidity
end Mo498243.IsoData


namespace Mo498243.IsoData

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
variable {L R : A ⥤ B} [L.Monoidal] [R.Monoidal]
variable (G : C ⥤ A) [G.Monoidal] (τ : G ⋙ L ≅ G ⋙ R) [τ.hom.IsMonoidal]

noncomputable def liftUnit : 𝟙_ (IsoData L R) ≅ (lift G τ).obj (𝟙_ C) := by
  refine mkIso (Functor.Monoidal.εIso G) ?_
  have h := NatTrans.IsMonoidal.unit (τ := τ.hom)
  change (ε L ≫ L.map (ε G)) ≫ τ.hom.app (𝟙_ C) = ε R ≫ R.map (ε G) at h
  have he := congrArg (fun m => η L ≫ m) h
  change L.map (ε G) ≫ τ.hom.app (𝟙_ C) = (η L ≫ ε R) ≫ R.map (ε G)
  simpa only [Category.assoc, Functor.Monoidal.η_ε_assoc] using he

noncomputable def liftTensor (X Y : C) :
    (lift G τ).obj X ⊗ (lift G τ).obj Y ≅ (lift G τ).obj (X ⊗ Y) := by
  refine mkIso (Functor.Monoidal.μIso G X Y) ?_
  have h := NatTrans.IsMonoidal.tensor (τ := τ.hom) X Y
  change (μ L (G.obj X) (G.obj Y) ≫ L.map (μ G X Y)) ≫ τ.hom.app (X ⊗ Y) =
    (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ R (G.obj X) (G.obj Y) ≫ R.map (μ G X Y) at h
  have he := congrArg (fun m => δ L (G.obj X) (G.obj Y) ≫ m) h
  change L.map (μ G X Y) ≫ τ.hom.app (X ⊗ Y) =
    (tensorObj L R ((lift G τ).obj X) ((lift G τ).obj Y)).transition.hom ≫ R.map (μ G X Y)
  rw [tensor_transition]
  change L.map (μ G X Y) ≫ τ.hom.app (X ⊗ Y) =
    (δ L (G.obj X) (G.obj Y) ≫ (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ R (G.obj X) (G.obj Y)) ≫
      R.map (μ G X Y)
  simpa only [Category.assoc, Functor.Monoidal.δ_μ_assoc] using he

noncomputable instance liftMonoidal : (lift G τ).Monoidal :=
  (show (lift G τ).CoreMonoidal from
    { εIso := liftUnit G τ
      μIso := liftTensor G τ
      μIso_hom_natural_left {X Y} f Z := by
        apply Hom.ext _ _
        change (G.map f ⊗ₘ 𝟙 (G.obj Z)) ≫ μ G Y Z =
          μ G X Z ≫ G.map (f ▷ Z)
        rw [tensorHom_id, μ_natural_left]
      μIso_hom_natural_right {Y Z} X f := by
        apply Hom.ext _ _
        change (𝟙 (G.obj X) ⊗ₘ G.map f) ≫ μ G X Z =
          μ G X Y ≫ G.map (X ◁ f)
        rw [id_tensorHom, μ_natural_right]
      associativity X Y Z := by
        apply Hom.ext _ _
        change (μ G X Y ⊗ₘ 𝟙 (G.obj Z)) ≫ μ G (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
          (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫
            (𝟙 (G.obj X) ⊗ₘ μ G Y Z) ≫ μ G X (Y ⊗ Z)
        rw [tensorHom_id, id_tensorHom, Functor.LaxMonoidal.associativity]
      left_unitality X := by
        apply Hom.ext _ _
        change (λ_ (G.obj X)).hom =
          (ε G ⊗ₘ 𝟙 (G.obj X)) ≫ μ G (𝟙_ C) X ≫ G.map (λ_ X).hom
        rw [tensorHom_id, Functor.LaxMonoidal.left_unitality]
      right_unitality X := by
        apply Hom.ext _ _
        change (ρ_ (G.obj X)).hom =
          (𝟙 (G.obj X) ⊗ₘ ε G) ≫ μ G X (𝟙_ C) ≫ G.map (ρ_ X).hom
        rw [id_tensorHom, Functor.LaxMonoidal.right_unitality] }).toMonoidal

end Mo498243.IsoData

namespace Mo498243.IsoData

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

section ExactLift

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Abelian B] [Abelian A]
variable {L R : A ⥤ B} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteLimits R]
  [PreservesFiniteColimits L] [PreservesFiniteColimits R]
variable (G : C ⥤ A) (τ : G ⋙ L ≅ G ⋙ R)

instance liftPreservesFiniteLimits [PreservesFiniteLimits G] :
    PreservesFiniteLimits (lift G τ) := by
  letI : PreservesFiniteLimits (lift G τ ⋙ forget L R) := by
    change PreservesFiniteLimits G
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (lift G τ) (forget L R)

instance liftPreservesFiniteColimits [PreservesFiniteColimits G] :
    PreservesFiniteColimits (lift G τ) := by
  letI : PreservesFiniteColimits (lift G τ ⋙ forget L R) := by
    change PreservesFiniteColimits G
    infer_instance
  exact preservesFiniteColimits_of_reflects_of_preserves (lift G τ) (forget L R)

end ExactLift

section BraidedLift

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
variable {L R : A ⥤ B} [L.Braided] [R.Braided]
variable (G : C ⥤ A) [G.Braided] (τ : G ⋙ L ≅ G ⋙ R) [τ.hom.IsMonoidal]

noncomputable instance liftBraided : (lift G τ).Braided where
  __ := liftMonoidal G τ
  braided X Y := by
    apply Hom.ext _ _
    change (Functor.Monoidal.μIso G X Y).hom ≫ G.map (β_ X Y).hom =
      (β_ (G.obj X) (G.obj Y)).hom ≫ (Functor.Monoidal.μIso G Y X).hom
    exact Functor.Braided.braided (F := G) X Y

end BraidedLift

section LinearAmbient

variable (k : Type*) [Field k]
variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]
variable (L R : A ⥤ B) [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]

def homSubmodule (X Y : IsoData L R) : Submodule k (X.obj ⟶ Y.obj) where
  __ := (homSubgroup X Y).toAddSubmonoid
  smul_mem' r f hf := by
    change L.map f ≫ Y.transition.hom = X.transition.hom ≫ R.map f at hf
    change L.map (r • f) ≫ Y.transition.hom = X.transition.hom ≫ R.map (r • f)
    simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    rw [hf]

def homModuleEquiv (X Y : IsoData L R) :
    (X ⟶ Y) ≃+ homSubmodule k L R X Y where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl
  map_add' f g := rfl

instance linearAmbient : Linear k (IsoData L R) where
  homModule X Y := (homModuleEquiv k L R X Y).module k
  smul_comp _ _ _ a f g := Hom.ext _ _ (Linear.smul_comp _ _ _ a f.hom g.hom)
  comp_smul _ _ _ f a g := Hom.ext _ _ (Linear.comp_smul _ _ _ f.hom a g.hom)

instance forgetLinear : (forget L R).Linear k where
  map_smul _ _ := rfl

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory B] [L.Monoidal] [R.Monoidal]
  [MonoidalPreadditive A] [MonoidalLinear k A]

instance monoidalPreadditiveAmbient : MonoidalPreadditive (IsoData L R) :=
  monoidalPreadditive_of_faithful (forget L R)

instance monoidalLinearAmbient : MonoidalLinear k (IsoData L R) :=
  MonoidalLinear.ofFaithful k (forget L R)

end Monoidal
end LinearAmbient
end Mo498243.IsoData

namespace Mo498243

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

section ExactEssImage

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (F : C ⥤ D) [F.Full] [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]

theorem quotientClosed_of_subobjectClosed
    (hs : ∀ (X : C) (Y : D) (i : Y ⟶ F.obj X) [Mono i], F.essImage Y)
    (X : C) (Y : D) (p : F.obj X ⟶ Y) [Epi p] : F.essImage Y := by
  obtain ⟨Z, ⟨e⟩⟩ := hs X (kernel p) (kernel.ι p)
  let f : Z ⟶ X := F.preimage (e.hom ≫ kernel.ι p)
  have he : F.map f ≫ (Iso.refl (F.obj X)).hom = e.hom ≫ kernel.ι p := by simp [f]
  let e1 : F.obj (cokernel f) ≅ cokernel (F.map f) := PreservesCokernel.iso F f
  let e2 : cokernel (F.map f) ≅ cokernel (kernel.ι p) :=
    cokernel.mapIso (F.map f) (kernel.ι p) e (Iso.refl _) he
  let e3 : cokernel (kernel.ι p) ≅ Y :=
    (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair p 0)))
  exact ⟨_, ⟨e1 ≪≫ e2 ≪≫ e3⟩⟩

end ExactEssImage

section UnitScalars

variable (k : Type*) [Field k]
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal] [F.Linear k] (hF : F.FullyFaithful)

include F hF in
theorem unitScalars_of_fullyFaithful
    (h : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C))) :
    Function.Bijective (fun a : k => a • 𝟙 (𝟙_ D)) := by
  let e := Functor.Monoidal.εIso F
  let q : (𝟙_ C ⟶ 𝟙_ C) ≃ (𝟙_ D ⟶ 𝟙_ D) :=
    hF.homEquiv.trans
      { toFun := fun f => e.hom ≫ f ≫ e.inv
        invFun := fun f => e.inv ≫ f ≫ e.hom
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
  have he (r : k) : q (r • 𝟙 (𝟙_ C)) = r • 𝟙 (𝟙_ D) := by
    change e.hom ≫ F.map (r • 𝟙 (𝟙_ C)) ≫ e.inv = _
    simp only [Functor.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, e.hom_inv_id]
  have hw : (fun r : k => r • 𝟙 (𝟙_ D)) = q ∘ (fun r : k => r • 𝟙 (𝟙_ C)) :=
    funext fun r => (he r).symm
  rw [hw]
  exact q.bijective.comp h

end UnitScalars

end Mo498243

namespace Mo498243

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

section RankStructure

universe a b
variable (K : Type a) [Field K]

noncomputable instance rankMonoidal : MonoidalCategory (RankVect K) :=
  Monoidal.transport (rankVectInclusion K).asEquivalence.symm

noncomputable instance rankInclusionMonoidal : (rankVectInclusion K).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (rankVectInclusion K).asEquivalence.symm).inverse.Monoidal

noncomputable instance rankBraiding : BraidedCategory (RankVect K) :=
  BraidedCategory.ofFullyFaithful (rankVectInclusion K)

noncomputable instance rankInclusionBraided : (rankVectInclusion K).Braided where
  __ := rankInclusionMonoidal K
  braided X Y := by
    let V := rankVectInclusion K
    change μ V X Y ≫ V.map (V.preimageIso
      ((Functor.Monoidal.μIso V X Y).symm ≪≫ β_ (V.obj X) (V.obj Y) ≪≫
        Functor.Monoidal.μIso V Y X)).hom = _
    simp <;> rfl

noncomputable instance rankSymmetric : SymmetricCategory (RankVect K) :=
  SymmetricCategory.ofFaithful (rankVectInclusion K)

noncomputable abbrev rankEquivalence : RankVect K ≌ FGModuleCat.{a} K :=
  (rankVectInclusion K).asEquivalence

noncomputable instance rankEquivalenceFunctorBraided : (rankEquivalence K).functor.Braided :=
  rankInclusionBraided K

noncomputable instance rankRightRigid : RightRigidCategory (RankVect K) :=
  rightRigidCategoryOfEquivalence (rankEquivalence K).toAdjunction

noncomputable instance rankInverseMonoidal : (rankEquivalence K).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (rankEquivalence K).symm).functor.Monoidal

instance rankEquivalenceMonoidal : (rankEquivalence K).IsMonoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (rankEquivalence K).symm).symm.IsMonoidal

abbrev fgInclusion : FGModuleCat.{a} K ⥤ ModuleCat.{a} K := (ModuleCat.isFG K).ι

instance fgInclusionFiniteLimits : PreservesFiniteLimits (fgInclusion K) :=
  inferInstanceAs (PreservesFiniteLimits (forget₂ (FGModuleCat.{a} K) (ModuleCat.{a} K)))

instance fgInclusionFiniteColimits : PreservesFiniteColimits (fgInclusion K) :=
  inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat.{a} K) (ModuleCat.{a} K)))

abbrev rankModuleInclusion : RankVect K ⥤ ModuleCat.{a} K :=
  rankVectInclusion K ⋙ fgInclusion K

instance rankMonoidalPreadditive : MonoidalPreadditive (RankVect K) :=
  monoidalPreadditive_of_faithful (rankVectInclusion K)

variable (k : Type b) [Field k] [Algebra k K]

instance fgModuleMonoidalLinear : MonoidalLinear k (FGModuleCat.{a} K) where
  whiskerLeft_smul X Y Z r f := by
    change X ◁ (algebraMap k K r • f) = algebraMap k K r • (X ◁ f)
    exact MonoidalLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight r X Y f Z := by
    change (algebraMap k K r • f) ▷ Z = algebraMap k K r • (f ▷ Z)
    exact MonoidalLinear.smul_whiskerRight _ _ _

instance rankLinear : Linear k (RankVect K) :=
  Linear.inducedCategory (rankVectObj K)

instance rankInclusionLinear : (rankVectInclusion K).Linear k :=
  Functor.inducedFunctorLinear k (rankVectObj K)

instance rankEquivalenceFunctorLinear : (rankEquivalence K).functor.Linear k :=
  rankInclusionLinear K k

instance rankMonoidalLinear : MonoidalLinear k (RankVect K) :=
  MonoidalLinear.ofFaithful k (rankVectInclusion K)

end RankStructure

section InverseBraiding

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]

noncomputable def braidedOfComp (G : A ⥤ B) (H : B ⥤ C)
    [G.Monoidal] [H.Braided] [H.Faithful] (hh : (G ⋙ H).LaxBraided)
    (hμ : ∀ X Y, hh.toLaxMonoidal.μ X Y = μ H (G.obj X) (G.obj Y) ≫ H.map (μ G X Y)) :
    G.Braided where
  __ := (inferInstance : G.Monoidal)
  braided X Y := by
    have h := hh.braided X Y
    change hh.toLaxMonoidal.μ X Y ≫ H.map (G.map (β_ X Y).hom) =
      (β_ (H.obj (G.obj X)) (H.obj (G.obj Y))).hom ≫ hh.toLaxMonoidal.μ Y X at h
    rw [hμ, hμ, Category.assoc, ← H.map_comp, ← Functor.LaxBraided.braided_assoc (F := H),
      ← H.map_comp] at h
    exact H.map_injective ((cancel_epi (μ H (G.obj X) (G.obj Y))).1 h)

noncomputable def inverseBraided (e : A ≌ B) [e.functor.Braided] [e.inverse.Monoidal]
    [e.IsMonoidal] : e.inverse.Braided := by
  letI : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  letI : e.counitIso.symm.hom.IsMonoidal := inferInstanceAs e.counitIso.inv.IsMonoidal
  let hh := Functor.LaxBraided.ofNatIso e.counitIso.symm
  exact braidedOfComp e.inverse e.functor hh (fun _ _ => rfl)

end InverseBraiding

noncomputable instance rankInverseBraided {K : Type a} [Field K] :
    (rankEquivalence K).inverse.Braided :=
  inverseBraided (rankEquivalence K)

end Mo498243

namespace Mo498243.S140

open CategoryTheory CategoryTheory.Limits MonoidalCategory ModuleCat TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ChangeOfRings

universe a b

variable {K A : Type a} [Field K] [CommRing A]

theorem extendTensorTmul (s : K →+* A) (V W : ModuleCat K)
    (a b : A) (v : V) (w : W) :
    (μ (extendScalars s) V W).hom ((a ⊗ₜ[K, s] v) ⊗ₜ[A] (b ⊗ₜ[K, s] w)) =
      (a * b) ⊗ₜ[K, s] (v ⊗ₜ[K] w) := by
  letI : Algebra K A := s.toAlgebra
  exact TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul (R := K) (A := A) v w a b

noncomputable instance extendBraided (s : K →+* A) :
    (extendScalars.{a,a,a} s).Braided where
  __ := (inferInstance : (extendScalars.{a,a,a} s).Monoidal)
  braided V W := by
    rw [← cancel_epi (δ (extendScalars s) V W)]
    simp only [Functor.Monoidal.δ_μ_assoc]
    apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro v w
    letI : Algebra K A := s.toAlgebra
    change (extendScalars s).map (β_ V W).hom ((1 : A) ⊗ₜ[K, s] (v ⊗ₜ[K] w)) =
      (μ (extendScalars s) W V).hom
        ((β_ ((extendScalars s).obj V) ((extendScalars s).obj W)).hom
          ((δ (extendScalars s) V W).hom ((1 : A) ⊗ₜ[K, s] (v ⊗ₜ[K] w))))
    erw [ExtendScalars.map_tmul, ModuleCat.MonoidalCategory.braiding_hom_apply]
    change (1 : A) ⊗ₜ[K, s] (w ⊗ₜ[K] v) =
      (μ (extendScalars s) W V).hom
        ((β_ ((extendScalars s).obj V) ((extendScalars s).obj W)).hom
          (((1 : A) ⊗ₜ[K, s] v) ⊗ₜ[A] ((1 : A) ⊗ₜ[K, s] w)))
    erw [ModuleCat.MonoidalCategory.braiding_hom_apply, extendTensorTmul, one_mul]

variable (k : Type b) [Field k] [Algebra k K] [Algebra k A]

theorem extendLinear (s : K →+* A)
    (hs : ∀ r : k, s (algebraMap k K r) = algebraMap k A r) :
    (extendScalars.{a,a,a} s).Linear k where
  map_smul {V W} f r := by
    apply ExtendScalars.hom_ext
    intro x
    change (extendScalars s).map (algebraMap k K r • f) ((1 : A) ⊗ₜ[K, s] x) =
      algebraMap k A r • (extendScalars s).map f ((1 : A) ⊗ₜ[K, s] x)
    erw [ExtendScalars.map_tmul, ExtendScalars.map_tmul]
    letI : Algebra K A := s.toAlgebra
    change (1 : A) ⊗ₜ[K] (algebraMap k K r • f x) =
      algebraMap k A r • ((1 : A) ⊗ₜ[K] f x)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hs, mul_one]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Mo498243.S140

/-!
The filtered-colimit coefficient construction follows the factory attempt
9a02af43f2894ad7917251475238b8ae. We work with the fibre functor after its
inclusion into modules.
-/

open CategoryTheory CategoryTheory.Limits

namespace Mo498243.S140

universe a c d b
variable {C : Type c} [Category.{d} C] [Abelian C]
variable {K : Type a} [Field K]
variable (F : C ⥤ ModuleCat.{a} K)

abbrev carrier := F ⋙ forget (ModuleCat.{a} K)
abbrev Points := (carrier F).Elements

instance [Small.{a} C] : Small.{a} (Points F) := by
  change Small.{a} (Σ X : C, (carrier F).obj X)
  infer_instance

instance [PreservesFiniteLimits F] : IsCofiltered (Points F) where
  nonempty := ⟨⟨⊤_ C, 0⟩⟩
  cone_objs X Y := by
    let P := carrier F
    let e := (PreservesLimitPair.iso P X.1 Y.1) ≪≫
      Types.binaryProductIso (P.obj X.1) (P.obj Y.1)
    let z := e.inv (X.2, Y.2)
    refine ⟨⟨X.1 ⨯ Y.1, z⟩, ⟨prod.fst, ?_⟩, ⟨prod.snd, ?_⟩, trivial⟩
    · have h : e.hom z = (X.2, Y.2) := ConcreteCategory.congr_hom e.inv_hom_id _
      have h₀ : e.hom ≫ ↾Prod.fst = P.map (prod.fst : X.1 ⨯ Y.1 ⟶ X.1) := by
        simp [e, PreservesLimitPair.iso_hom]
      exact (congrArg (fun f => f z) h₀.symm).trans (congrArg Prod.fst h)
    · have h : e.hom z = (X.2, Y.2) := ConcreteCategory.congr_hom e.inv_hom_id _
      have h₀ : e.hom ≫ ↾Prod.snd = P.map (prod.snd : X.1 ⨯ Y.1 ⟶ Y.1) := by
        simp [e, PreservesLimitPair.iso_hom]
      exact (congrArg (fun f => f z) h₀.symm).trans (congrArg Prod.snd h)
  cone_maps {X Y} f g := by
    let P := carrier F
    have h : P.map f.val X.2 = P.map g.val X.2 := f.property.trans g.property.symm
    let e := (PreservesEqualizer.iso P f.val g.val) ≪≫
      Types.equalizerIso (P.map f.val) (P.map g.val)
    let z := e.inv ⟨X.2, h⟩
    have hz : e.hom z = ⟨X.2, h⟩ := ConcreteCategory.congr_hom e.inv_hom_id _
    refine ⟨⟨equalizer f.val g.val, z⟩, ⟨equalizer.ι _ _, ?_⟩, ?_⟩
    · have h₀ : e.hom ≫ ↾Subtype.val = P.map (equalizer.ι f.val g.val) := by
        simp [e, PreservesEqualizer.iso_hom]
      exact (congrArg (fun f => f z) h₀.symm).trans (congrArg Subtype.val hz)
    · apply Subtype.ext
      exact equalizer.condition _ _

noncomputable abbrev dualDiagram : (Points F)ᵒᵖ ⥤ ModuleCat.{a} K where
  obj X := ModuleCat.of K (Module.Dual K (F.obj X.unop.1))
  map f := ModuleCat.ofHom (LinearMap.dualMap (F.map f.unop.val).hom)
  map_id X := by
    ext φ x
    change φ ((F.map (𝟙 X.unop.1)).hom x) = φ x
    rw [F.map_id]
    rfl
  map_comp f g := by
    ext φ x
    change φ ((F.map (g.unop.val ≫ f.unop.val)).hom x) =
      φ ((F.map f.unop.val).hom ((F.map g.unop.val).hom x))
    rw [F.map_comp]
    rfl

variable [Small.{a} C] [LocallySmall.{a} C]

instance forget_preserves_points [PreservesFiniteLimits F] :
    PreservesColimitsOfShape (Points F)ᵒᵖ (forget (ModuleCat.{a} K)) := by
  let e := equivSmallModel.{a} (Points F)ᵒᵖ
  letI : IsFiltered (SmallModel.{a} (Points F)ᵒᵖ) := IsFiltered.of_equivalence e
  exact preservesColimitsOfShape_of_equiv e.symm _

noncomputable abbrev Coefficients := colimit (dualDiagram F)

noncomputable def coeff (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X)) :
    Coefficients F :=
  (colimit.ι (dualDiagram F) (Opposite.op (Functor.elementsMk (carrier F) X x))).hom φ

theorem coeff_zero_iff [PreservesFiniteLimits F]
    (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X)) :
    coeff F X x φ = 0 ↔
      ∃ (Y : C) (y : F.obj Y) (f : Y ⟶ X),
        (F.map f).hom y = x ∧ φ.comp (F.map f).hom = 0 := by
  let i := Opposite.op (Functor.elementsMk (carrier F) X x)
  let V := dualDiagram F
  let U := forget (ModuleCat.{a} K)
  let t := U.mapCocone (colimit.cocone V)
  have hc : IsColimit t := isColimitOfPreserves U (colimit.isColimit V)
  constructor
  · intro hx
    have h₀ : t.ι.app i φ = t.ι.app i (0 : V.obj i) := by
      change coeff F X x φ = (colimit.ι V i).hom 0
      rw [hx, map_zero]
    obtain ⟨j, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff (V ⋙ U) hc).1 h₀
    change (V.map f).hom φ = (V.map g).hom 0 at hfg
    exact ⟨j.unop.1, j.unop.2, f.unop.val, f.unop.property, hfg.trans (map_zero _)⟩
  · rintro ⟨Y, y, f, hfy, hφ⟩
    let j := Opposite.op (Functor.elementsMk (carrier F) Y y)
    let m : i ⟶ j := (CategoryOfElements.homMk _ _ f hfy).op
    have h := ConcreteCategory.congr_hom (colimit.w V m) φ
    change (colimit.ι V j).hom (φ.comp (F.map f).hom) = coeff F X x φ at h
    rw [hφ] at h
    rw [← h]
    exact map_zero _

theorem coeff_natural {X Y : C} (f : X ⟶ Y)
    (x : F.obj X) (φ : Module.Dual K (F.obj Y)) :
    coeff F X x (φ.comp (F.map f).hom) = coeff F Y ((F.map f).hom x) φ := by
  let i := Functor.elementsMk (carrier F) X x
  let j := Functor.elementsMk (carrier F) Y ((F.map f).hom x)
  let m := CategoryOfElements.homMk i j f rfl
  exact ConcreteCategory.congr_hom (colimit.w (dualDiagram F) m.op) φ

theorem coeff_surjective [PreservesFiniteLimits F] (c : Coefficients F) :
    ∃ (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X)), coeff F X x φ = c := by
  let V := dualDiagram F
  let U := forget (ModuleCat.{a} K)
  obtain ⟨i, φ, hφ⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves U (colimit.isColimit V)) c
  exact ⟨i.unop.1, i.unop.2, φ, hφ⟩

theorem exists_least_support [PreservesFiniteLimits F] (X : C)
    [FiniteDimensional K (F.obj X)] (x : F.obj X) :
    ∃ (Y : C) (y : F.obj Y) (f : Y ⟶ X), (F.map f).hom y = x ∧
      ∀ (Z : C) (z : F.obj Z) (g : Z ⟶ X), (F.map g).hom z = x →
        LinearMap.range (F.map f).hom ≤ LinearMap.range (F.map g).hom := by
  classical
  let P (n : ℕ) := ∃ (Y : C) (y : F.obj Y) (f : Y ⟶ X),
    (F.map f).hom y = x ∧ Module.finrank K (LinearMap.range (F.map f).hom) = n
  have hex : ∃ n, P n :=
    ⟨_, X, x, 𝟙 X, by rw [F.map_id]; rfl, rfl⟩
  obtain ⟨Y, y, f, hfy, hf⟩ := Nat.find_spec hex
  refine ⟨Y, y, f, hfy, ?_⟩
  intro Z z g hgz
  let t := Functor.elementsMk (carrier F) X x
  let i := Functor.elementsMk (carrier F) Y y
  let j := Functor.elementsMk (carrier F) Z z
  let f' : i ⟶ t := CategoryOfElements.homMk i t f hfy
  let g' : j ⟶ t := CategoryOfElements.homMk j t g hgz
  obtain ⟨w, a, b, hab⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨w', p, hp⟩ := IsCofilteredOrEmpty.cone_maps (a ≫ f') (b ≫ g')
  let u := p ≫ a ≫ f'
  have hu : u = p ≫ b ≫ g' := hp
  have hcalc : Nat.find hex ≤ Module.finrank K (LinearMap.range (F.map u.val).hom) :=
    Nat.find_min' hex ⟨w'.1, w'.2, u.val, u.property, rfl⟩
  have hle₁ : LinearMap.range (F.map u.val).hom ≤ LinearMap.range (F.map f).hom := by
    change LinearMap.range (F.map (p.val ≫ a.val ≫ f)).hom ≤ _
    rw [← Category.assoc, F.map_comp]
    exact LinearMap.range_comp_le_range _ _
  have hle₂ : LinearMap.range (F.map u.val).hom ≤ LinearMap.range (F.map g).hom := by
    rw [hu]
    change LinearMap.range (F.map (p.val ≫ b.val ≫ g)).hom ≤ _
    rw [← Category.assoc, F.map_comp]
    exact LinearMap.range_comp_le_range _ _
  have heq := Submodule.eq_of_le_of_finrank_le hle₁ (hf.trans_le hcalc)
  exact heq ▸ hle₂

theorem exists_support_inside [PreservesFiniteLimits F] (X : C)
    [FiniteDimensional K (F.obj X)] (W : Submodule K (F.obj X))
    (x : F.obj X) (h : ∀ φ ∈ W.dualAnnihilator, coeff F X x φ = 0) :
    ∃ (Y : C) (y : F.obj Y) (f : Y ⟶ X), (F.map f).hom y = x ∧
      LinearMap.range (F.map f).hom ≤ W := by
  obtain ⟨Y, y, f, hfy, hf⟩ := exists_least_support F X x
  refine ⟨Y, y, f, hfy, ?_⟩
  intro z hz
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W z).1
  intro φ hφ
  obtain ⟨Z, w, g, hw, hzero⟩ := (coeff_zero_iff F X x φ).1 (h φ hφ)
  obtain ⟨w', rfl⟩ := hf Z w g hw hz
  exact LinearMap.congr_fun hzero w'

theorem exists_map_range_eq [F.Additive] [PreservesFiniteLimits F] (X : C)
    [FiniteDimensional K (F.obj X)] (W : Submodule K (F.obj X))
    (h : ∀ x ∈ W, ∀ φ ∈ W.dualAnnihilator, coeff F X x φ = 0) :
    ∃ (Y : C) (f : Y ⟶ X), LinearMap.range (F.map f).hom = W := by
  classical
  let P (n : ℕ) := ∃ (Y : C) (f : Y ⟶ X),
    LinearMap.range (F.map f).hom ≤ W ∧
      Module.finrank K W - Module.finrank K (LinearMap.range (F.map f).hom) = n
  have hex : ∃ n, P n :=
    ⟨_, X, 0, by simp, rfl⟩
  obtain ⟨Y, f, hf, hmin⟩ := Nat.find_spec hex
  refine ⟨Y, f, le_antisymm hf ?_⟩
  intro x hx
  obtain ⟨Z, z, g, hgz, hg⟩ := exists_support_inside F X W x (h x hx)
  let m : Y ⊞ Z ⟶ X := biprod.desc f g
  have hleft : LinearMap.range (F.map f).hom ≤ LinearMap.range (F.map m).hom := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    refine ⟨(F.map biprod.inl).hom v, ?_⟩
    change (F.map (biprod.inl : Y ⟶ Y ⊞ Z) ≫ F.map m).hom v = _
    rw [← F.map_comp, biprod.inl_desc]
  have hright : LinearMap.range (F.map g).hom ≤ LinearMap.range (F.map m).hom := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    refine ⟨(F.map biprod.inr).hom v, ?_⟩
    change (F.map (biprod.inr : Z ⟶ Y ⊞ Z) ≫ F.map m).hom v = _
    rw [← F.map_comp, biprod.inr_desc]
  have hsplit : F.map m = F.map biprod.fst ≫ F.map f + F.map biprod.snd ≫ F.map g := by
    change F.map (biprod.desc f g) = _
    rw [biprod.desc_eq, F.map_add, F.map_comp, F.map_comp]
  have hm : LinearMap.range (F.map m).hom ≤ W := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    rw [hsplit]
    change (F.map f).hom ((F.map biprod.fst).hom v) +
      (F.map g).hom ((F.map biprod.snd).hom v) ∈ W
    exact W.add_mem (hf (LinearMap.mem_range_self _ _)) (hg (LinearMap.mem_range_self _ _))
  have hbound := Submodule.finrank_mono hm
  have hminimal := Nat.find_min' hex ⟨Y ⊞ Z, m, hm, rfl⟩
  have hdim : Module.finrank K (LinearMap.range (F.map m).hom) ≤
      Module.finrank K (LinearMap.range (F.map f).hom) := by omega
  rw [Submodule.eq_of_le_of_finrank_le hleft hdim]
  exact hright ⟨z, hgz⟩

noncomputable def coeffLift {W : Type a} [AddCommGroup W] [Module K W]
    (l : ∀ (X : C) (x : F.obj X), Module.Dual K (F.obj X) →ₗ[K] W)
    (compatible : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X) (φ : Module.Dual K (F.obj Y)),
      l X x (φ.comp (F.map f).hom) = l Y ((F.map f).hom x) φ) :
    Coefficients F →ₗ[K] W := by
  refine (colimit.desc (dualDiagram F) ⟨ModuleCat.of K W, ?_⟩).hom
  refine ⟨fun i => ModuleCat.ofHom (l i.unop.1 i.unop.2), ?_⟩
  intro i j m
  ext φ
  exact (compatible m.unop.val j.unop.2 φ).trans
    (congrArg (fun x => l i.unop.1 x φ) m.unop.property)

@[simp] theorem coeffLift_apply {W : Type a} [AddCommGroup W] [Module K W]
    (l : ∀ (X : C) (x : F.obj X), Module.Dual K (F.obj X) →ₗ[K] W)
    (compatible : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X) (φ : Module.Dual K (F.obj Y)),
      l X x (φ.comp (F.map f).hom) = l Y ((F.map f).hom x) φ)
    (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X)) :
    coeffLift F l compatible (coeff F X x φ) = l X x φ := by
  unfold coeffLift
  exact ConcreteCategory.congr_hom (colimit.ι_desc (F := dualDiagram F) _
    (Opposite.op (Functor.elementsMk (carrier F) X x))) φ

noncomputable def coeffLinear (X : C) (x : F.obj X) :
    Module.Dual K (F.obj X) →ₗ[K] Coefficients F :=
  (colimit.ι (dualDiagram F) (Opposite.op (Functor.elementsMk (carrier F) X x))).hom

section Monoidal
open scoped MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory C] [F.Monoidal]

noncomputable def tensorVector {X Y : C} (x : F.obj X) (y : F.obj Y) : F.obj (X ⊗ Y) :=
  (μ F X Y).hom (x ⊗ₜ[K] y)

noncomputable def tensorForm {X Y : C} (φ : Module.Dual K (F.obj X))
    (ψ : Module.Dual K (F.obj Y)) : Module.Dual K (F.obj (X ⊗ Y)) :=
  ((TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map φ ψ)).comp (δ F X Y).hom

theorem tensorVector_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : F.obj X) (y : F.obj Y) :
    (F.map (f ⊗ₘ g)).hom (tensorVector F x y) =
      tensorVector F ((F.map f).hom x) ((F.map g).hom y) := by
  change ((μ F X Y) ≫ F.map (f ⊗ₘ g)).hom (x ⊗ₜ[K] y) = _
  rw [← μ_natural]
  rfl

theorem tensorForm_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (φ : Module.Dual K (F.obj X')) (ψ : Module.Dual K (F.obj Y')) :
    (tensorForm F φ ψ).comp (F.map (f ⊗ₘ g)).hom =
      tensorForm F (φ.comp (F.map f).hom) (ψ.comp (F.map g).hom) := by
  unfold tensorForm
  rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← δ_natural, ModuleCat.hom_comp,
    ModuleCat.hom_tensorHom, TensorProduct.map_comp]
  simp only [LinearMap.comp_assoc]

noncomputable def tensorFormLinear (X Y : C) :
    Module.Dual K (F.obj X) →ₗ[K] Module.Dual K (F.obj Y) →ₗ[K] Module.Dual K (F.obj (X ⊗ Y)) where
  toFun φ :=
    { toFun := tensorForm F φ
      map_add' := by
        intro ψ θ
        unfold tensorForm
        rw [TensorProduct.map_add_right, LinearMap.comp_add, LinearMap.add_comp]
      map_smul' := by
        intro a ψ
        unfold tensorForm
        rw [TensorProduct.map_smul_right, LinearMap.comp_smul, LinearMap.smul_comp]
        rfl }
  map_add' := by
    intro φ ψ
    ext θ : 1
    change tensorForm F (φ + ψ) θ = tensorForm F φ θ + tensorForm F ψ θ
    unfold tensorForm
    rw [TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' := by
    intro a φ
    ext ψ : 1
    change tensorForm F (a • φ) ψ = a • tensorForm F φ ψ
    unfold tensorForm
    rw [TensorProduct.map_smul_left, LinearMap.comp_smul, LinearMap.smul_comp]

noncomputable def rightMaps (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X))
    (Y : C) (y : F.obj Y) : Module.Dual K (F.obj Y) →ₗ[K] Coefficients F :=
  (coeffLinear F (X ⊗ Y) (tensorVector F x y)).comp (tensorFormLinear F X Y φ)

theorem rightMaps_compatible (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X))
    {Y Y' : C} (g : Y ⟶ Y') (y : F.obj Y) (ψ : Module.Dual K (F.obj Y')) :
    rightMaps F X x φ Y y (ψ.comp (F.map g).hom) =
      rightMaps F X x φ Y' ((F.map g).hom y) ψ := by
  change coeff F (X ⊗ Y) (tensorVector F x y) (tensorForm F φ (ψ.comp (F.map g).hom)) =
    coeff F (X ⊗ Y') (tensorVector F x ((F.map g).hom y)) (tensorForm F φ ψ)
  have h := coeff_natural F (𝟙 X ⊗ₘ g) (tensorVector F x y) (tensorForm F φ ψ)
  rw [tensorForm_natural, tensorVector_natural, F.map_id] at h
  exact h

noncomputable def coeffMulRight (X : C) (x : F.obj X)
    (φ : Module.Dual K (F.obj X)) : Coefficients F →ₗ[K] Coefficients F :=
  coeffLift F (rightMaps F X x φ) (rightMaps_compatible F X x φ)

@[simp] theorem coeffMulRight_apply (X Y : C)
    (x : F.obj X) (y : F.obj Y) (φ : Module.Dual K (F.obj X)) (ψ : Module.Dual K (F.obj Y)) :
    coeffMulRight F X x φ (coeff F Y y ψ) =
      coeff F (X ⊗ Y) (tensorVector F x y) (tensorForm F φ ψ) :=
  coeffLift_apply F (rightMaps F X x φ) (rightMaps_compatible F X x φ) Y y ψ

noncomputable def leftMaps [PreservesFiniteLimits F] (X : C) (x : F.obj X) :
    Module.Dual K (F.obj X) →ₗ[K] Coefficients F →ₗ[K] Coefficients F where
  toFun := coeffMulRight F X x
  map_add' := by
    intro φ ψ
    ext c : 1
    obtain ⟨Y, y, θ, rfl⟩ := coeff_surjective F c
    change coeffMulRight F X x (φ + ψ) (coeff F Y y θ) =
      coeffMulRight F X x φ (coeff F Y y θ) + coeffMulRight F X x ψ (coeff F Y y θ)
    simp only [coeffMulRight_apply]
    change (coeffLinear F _ _) (tensorFormLinear F X Y (φ + ψ) θ) =
      (coeffLinear F _ _) (tensorFormLinear F X Y φ θ) +
        (coeffLinear F _ _) (tensorFormLinear F X Y ψ θ)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' := by
    intro a φ
    ext c : 1
    obtain ⟨Y, y, θ, rfl⟩ := coeff_surjective F c
    change coeffMulRight F X x (a • φ) (coeff F Y y θ) =
      a • coeffMulRight F X x φ (coeff F Y y θ)
    simp only [coeffMulRight_apply]
    change (coeffLinear F _ _) (tensorFormLinear F X Y (a • φ) θ) =
      a • (coeffLinear F _ _) (tensorFormLinear F X Y φ θ)
    rw [map_smul, LinearMap.smul_apply, map_smul]

theorem leftMaps_compatible [PreservesFiniteLimits F] {X X' : C}
    (f : X ⟶ X') (x : F.obj X) (φ : Module.Dual K (F.obj X')) :
    leftMaps F X x (φ.comp (F.map f).hom) = leftMaps F X' ((F.map f).hom x) φ := by
  ext c : 1
  obtain ⟨Y, y, ψ, rfl⟩ := coeff_surjective F c
  change coeffMulRight F X x (φ.comp (F.map f).hom) (coeff F Y y ψ) =
    coeffMulRight F X' ((F.map f).hom x) φ (coeff F Y y ψ)
  simp only [coeffMulRight_apply]
  have h := coeff_natural F (f ⊗ₘ 𝟙 Y) (tensorVector F x y) (tensorForm F φ ψ)
  rw [tensorForm_natural, tensorVector_natural, F.map_id] at h
  exact h

noncomputable def coeffMul [PreservesFiniteLimits F] :
    Coefficients F →ₗ[K] Coefficients F →ₗ[K] Coefficients F :=
  coeffLift F (leftMaps F) (leftMaps_compatible F)

@[simp] theorem coeffMul_apply [PreservesFiniteLimits F] (X Y : C)
    (x : F.obj X) (y : F.obj Y) (φ : Module.Dual K (F.obj X)) (ψ : Module.Dual K (F.obj Y)) :
    coeffMul F (coeff F X x φ) (coeff F Y y ψ) =
      coeff F (X ⊗ Y) (tensorVector F x y) (tensorForm F φ ψ) := by
  have h := coeffLift_apply F (leftMaps F) (leftMaps_compatible F) X x φ
  exact (LinearMap.congr_fun h (coeff F Y y ψ)).trans (coeffMulRight_apply F X Y x y φ ψ)

@[simp] theorem tensorForm_vector {X Y : C} (x : F.obj X) (y : F.obj Y)
    (φ : Module.Dual K (F.obj X)) (ψ : Module.Dual K (F.obj Y)) :
    tensorForm F φ ψ (tensorVector F x y) = φ x * ψ y := by
  have h := ConcreteCategory.congr_hom (Functor.Monoidal.μ_δ F X Y) (x ⊗ₜ[K] y)
  change (δ F X Y).hom (tensorVector F x y) = x ⊗ₜ[K] y at h
  change (TensorProduct.lid K K) (TensorProduct.map φ ψ
    ((δ F X Y).hom (tensorVector F x y))) = _
  rw [h, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

theorem tensorVector_ext {X Y : C} {P : Type a} [AddCommGroup P] [Module K P]
    {φ ψ : F.obj (X ⊗ Y) →ₗ[K] P}
    (h : ∀ (x : F.obj X) (y : F.obj Y), φ (tensorVector F x y) = ψ (tensorVector F x y)) :
    φ = ψ := by
  have he : φ.comp (μ F X Y).hom = ψ.comp (μ F X Y).hom := TensorProduct.ext' h
  ext z
  have hz := ConcreteCategory.congr_hom (Functor.Monoidal.δ_μ F X Y) z
  change (μ F X Y).hom ((δ F X Y).hom z) = z at hz
  have he' := LinearMap.congr_fun he ((δ F X Y).hom z)
  change φ ((μ F X Y).hom ((δ F X Y).hom z)) =
    ψ ((μ F X Y).hom ((δ F X Y).hom z)) at he'
  simpa only [hz] using he'

theorem tensorVector_assoc (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    (F.map (α_ X Y Z).hom).hom (tensorVector F (tensorVector F x y) z) =
      tensorVector F x (tensorVector F y z) :=
  ConcreteCategory.congr_hom (Functor.LaxMonoidal.associativity F X Y Z)
    ((x ⊗ₜ[K] y) ⊗ₜ[K] z)

theorem tensorForm_assoc (X Y Z : C) (φ : Module.Dual K (F.obj X))
    (ψ : Module.Dual K (F.obj Y)) (θ : Module.Dual K (F.obj Z)) :
    (tensorForm F φ (tensorForm F ψ θ)).comp (F.map (α_ X Y Z).hom).hom =
      tensorForm F (tensorForm F φ ψ) θ := by
  apply tensorVector_ext F
  intro xy z
  have h : (tensorForm F φ (tensorForm F ψ θ)).comp
      ((F.map (α_ X Y Z).hom).hom.comp
        ((μ F (X ⊗ Y) Z).hom.comp
          ((TensorProduct.mk K (F.obj (X ⊗ Y)) (F.obj Z)).flip z))) =
      θ z • tensorForm F φ ψ := by
    apply tensorVector_ext F
    intro x y
    change tensorForm F φ (tensorForm F ψ θ)
      ((F.map (α_ X Y Z).hom).hom (tensorVector F (tensorVector F x y) z)) =
        θ z * tensorForm F φ ψ (tensorVector F x y)
    rw [tensorVector_assoc]
    simp only [tensorForm_vector]
    ring
  exact (LinearMap.congr_fun h xy).trans (by
    simp [tensorForm_vector, mul_comm])

theorem coeffMul_assoc [PreservesFiniteLimits F] (a b c : Coefficients F) :
    coeffMul F (coeffMul F a b) c = coeffMul F a (coeffMul F b c) := by
  obtain ⟨X, x, φ, rfl⟩ := coeff_surjective F a
  obtain ⟨Y, y, ψ, rfl⟩ := coeff_surjective F b
  obtain ⟨Z, z, θ, rfl⟩ := coeff_surjective F c
  simp only [coeffMul_apply]
  have h := coeff_natural F (α_ X Y Z).hom
    (tensorVector F (tensorVector F x y) z) (tensorForm F φ (tensorForm F ψ θ))
  rw [tensorForm_assoc, tensorVector_assoc] at h
  exact h

end Monoidal

section Braided
open scoped MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [BraidedCategory C] [F.Braided]

theorem tensorVector_braid 
    (X Y : C) (x : F.obj X) (y : F.obj Y) :
    (F.map (β_ X Y).hom).hom (tensorVector F x y) = tensorVector F y x := by
  have h := ConcreteCategory.congr_hom (Functor.LaxBraided.braided (F := F) X Y)
    (x ⊗ₜ[K] y)
  exact h

theorem tensorForm_braid 
    (X Y : C) (φ : Module.Dual K (F.obj X)) (ψ : Module.Dual K (F.obj Y)) :
    (tensorForm F ψ φ).comp (F.map (β_ X Y).hom).hom = tensorForm F φ ψ := by
  apply tensorVector_ext F
  intro x y
  change tensorForm F ψ φ ((F.map (β_ X Y).hom).hom (tensorVector F x y)) = _
  rw [tensorVector_braid]
  simp [mul_comm]

theorem coeffMul_comm  [PreservesFiniteLimits F]
    (a b : Coefficients F) : coeffMul F a b = coeffMul F b a := by
  obtain ⟨X, x, φ, rfl⟩ := coeff_surjective F a
  obtain ⟨Y, y, ψ, rfl⟩ := coeff_surjective F b
  simp only [coeffMul_apply]
  have h := coeff_natural F (β_ X Y).hom (tensorVector F x y) (tensorForm F ψ φ)
  rw [tensorForm_braid, tensorVector_braid] at h
  exact h

end Braided

section Monoidal
open scoped MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal]

noncomputable def unitVector (a : K) : F.obj (𝟙_ C) := (ε F).hom a
noncomputable def unitForm : Module.Dual K (F.obj (𝟙_ C)) := (η F).hom

theorem tensorVector_unit (X : C) (a : K) (x : F.obj X) :
    (F.map (λ_ X).hom).hom (tensorVector F (unitVector F a) x) = a • x :=
  ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality F X).symm (a ⊗ₜ[K] x)

theorem tensorForm_unit (X : C) (φ : Module.Dual K (F.obj X)) :
    tensorForm F (unitForm F) φ = φ.comp (F.map (λ_ X).hom).hom := by
  apply tensorVector_ext F
  intro y x
  have hy : unitVector F (unitForm F y) = y :=
    ConcreteCategory.congr_hom (Functor.Monoidal.η_ε F) y
  have h := tensorVector_unit F X (unitForm F y) x
  rw [hy] at h
  change tensorForm F (unitForm F) φ (tensorVector F y x) =
    φ ((F.map (λ_ X).hom).hom (tensorVector F y x))
  rw [h, tensorForm_vector]
  simp [smul_eq_mul]

theorem coeffMul_leftScalar [PreservesFiniteLimits F] (a : K)
    (X : C) (x : F.obj X) (φ : Module.Dual K (F.obj X)) :
    coeffMul F (coeff F (𝟙_ C) (unitVector F a) (unitForm F)) (coeff F X x φ) =
      coeff F X (a • x) φ := by
  simp only [coeffMul_apply, tensorForm_unit]
  rw [coeff_natural, tensorVector_unit]

theorem coeffMul_one_left [PreservesFiniteLimits F] (c : Coefficients F) :
    coeffMul F (coeff F (𝟙_ C) (unitVector F 1) (unitForm F)) c = c := by
  obtain ⟨X, x, φ, rfl⟩ := coeff_surjective F c
  rw [coeffMul_leftScalar, one_smul]

theorem coeff_add_vec [F.Additive] [PreservesFiniteLimits F] (X : C)
    (x y : F.obj X) (φ : Module.Dual K (F.obj X)) :
    coeff F X (x + y) φ = coeff F X x φ + coeff F X y φ := by
  let i := Functor.elementsMk (carrier F) X x
  let j := Functor.elementsMk (carrier F) X y
  obtain ⟨w, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  have ha : (F.map a.val).hom w.2 = x := a.property
  have hb : (F.map b.val).hom w.2 = y := b.property
  have hab : (F.map (a.val + b.val)).hom w.2 = x + y := by
    rw [F.map_add]
    change (F.map a.val).hom w.2 + (F.map b.val).hom w.2 = _
    rw [ha, hb]
  rw [← hab, ← coeff_natural F (a.val + b.val) w.2 φ, F.map_add]
  change (coeffLinear F w.1 w.2) (φ.comp ((F.map a.val).hom + (F.map b.val).hom)) =
    coeff F X x φ + coeff F X y φ
  rw [LinearMap.comp_add, map_add]
  change coeff F w.1 w.2 (φ.comp (F.map a.val).hom) +
    coeff F w.1 w.2 (φ.comp (F.map b.val).hom) = _
  rw [coeff_natural, coeff_natural, ha, hb]

end Monoidal

section Braided
open scoped MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [BraidedCategory C] [F.Braided]

noncomputable abbrev coeffRing [PreservesFiniteLimits F] : CommRing (Coefficients F) where
  __ := (inferInstance : AddCommGroup (Coefficients F))
  mul a b := coeffMul F a b
  one := coeff F (𝟙_ C) (unitVector F 1) (unitForm F)
  mul_assoc := coeffMul_assoc F
  mul_comm := coeffMul_comm F
  one_mul := coeffMul_one_left F
  mul_one a := (coeffMul_comm F a _).trans (coeffMul_one_left F a)
  zero_mul a := by
    change coeffMul F 0 a = 0
    rw [map_zero]
    rfl
  mul_zero a := map_zero (coeffMul F a)
  left_distrib a b c := map_add (coeffMul F a) b c
  right_distrib a b c := by
    change coeffMul F (a + b) c = coeffMul F a c + coeffMul F b c
    rw [map_add]
    rfl

section Scalars
noncomputable section
variable [F.Additive] [PreservesFiniteLimits F]
local instance : CommRing (Coefficients F) := coeffRing F

noncomputable def leftScalar : K →+* Coefficients F where
  toFun a := coeff F (𝟙_ C) (unitVector F a) (unitForm F)
  map_one' := rfl
  map_zero' := by
    change coeff F (𝟙_ C) (unitVector F 0) (unitForm F) = 0
    have hu : unitVector F 0 = 0 := map_zero (ε F).hom
    rw [hu]
    have h := coeff_add_vec F (𝟙_ C) 0 0 (unitForm F)
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  map_add' a b := by
    have hu : unitVector F (a + b) = unitVector F a + unitVector F b := map_add (ε F).hom a b
    change coeff F (𝟙_ C) (unitVector F (a + b)) (unitForm F) = _
    rw [hu, coeff_add_vec]
  map_mul' a b := by
    change coeff F (𝟙_ C) (unitVector F (a * b)) (unitForm F) =
      coeffMul F (coeff F (𝟙_ C) (unitVector F a) (unitForm F))
        (coeff F (𝟙_ C) (unitVector F b) (unitForm F))
    rw [coeffMul_leftScalar]
    exact congrArg (fun z => coeff F (𝟙_ C) z (unitForm F))
      (map_smul (ε F).hom a b)

noncomputable def rightScalar : K →+* Coefficients F where
  toFun a := a • (1 : Coefficients F)
  map_one' := one_smul _ _
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _
  map_mul' a b := by
    change (a * b) • (1 : Coefficients F) =
      coeffMul F (a • (1 : Coefficients F)) (b • (1 : Coefficients F))
    rw [map_smul (coeffMul F), LinearMap.smul_apply, map_smul (coeffMul F _), mul_smul]
    change a • b • (1 : Coefficients F) =
      a • b • coeffMul F (coeff F (𝟙_ C) (unitVector F 1) (unitForm F)) 1
    rw [coeffMul_one_left]

theorem leftScalar_mul_coeff (a : K) (X : C) (x : F.obj X)
    (φ : Module.Dual K (F.obj X)) :
    leftScalar F a * coeff F X x φ = coeff F X (a • x) φ :=
  coeffMul_leftScalar F a X x φ

theorem rightScalar_mul_coeff (a : K) (X : C) (x : F.obj X)
    (φ : Module.Dual K (F.obj X)) :
    rightScalar F a * coeff F X x φ = coeff F X x (a • φ) := by
  change (coeffMul F (a • (1 : Coefficients F))) (coeff F X x φ) = _
  rw [map_smul (coeffMul F), LinearMap.smul_apply]
  change a • coeffMul F (coeff F (𝟙_ C) (unitVector F 1) (unitForm F))
    (coeff F X x φ) = _
  rw [coeffMul_one_left]
  exact (map_smul (coeffLinear F X x) a φ).symm

noncomputable def coeffEvaluation : Coefficients F →ₗ[K] K :=
  coeffLift F (fun X x => (Module.Dual.eval K (F.obj X)) x) (by intros; rfl)

theorem coeffEvaluation_unit : coeffEvaluation F 1 = 1 := by
  change coeffEvaluation F (coeff F (𝟙_ C) (unitVector F 1) (unitForm F)) = 1
  unfold coeffEvaluation
  refine (coeffLift_apply F (fun X x => (Module.Dual.eval K (F.obj X)) x)
    (by intros; rfl) _ _ _).trans ?_
  exact ConcreteCategory.congr_hom (Functor.Monoidal.ε_η F) 1

theorem coeffRing_nontrivial : Nontrivial (Coefficients F) := by
  have h : (0 : Coefficients F) ≠ 1 := by
    intro h
    have he := congrArg (fun z => coeffEvaluation F z) h
    rw [map_zero, coeffEvaluation_unit] at he
    exact zero_ne_one he
  exact ⟨0, 1, h⟩


theorem scalarAgreement {k : Type b} [Field k] [Algebra k K] [Linear k C]
    (h : ∀ {X Y : C} (c : k) (f : X ⟶ Y),
      (F.map (c • f)).hom = (algebraMap k K c) • (F.map f).hom)
    (c : k) :
    leftScalar F (algebraMap k K c) = rightScalar F (algebraMap k K c) := by
  let r := algebraMap k K c
  let e := unitVector F 1
  let f : (𝟙_ C) ⟶ (𝟙_ C) := c • 𝟙 (𝟙_ C)
  have hf : (F.map f).hom = r • LinearMap.id := by
    change (F.map (c • 𝟙 (𝟙_ C))).hom = _
    rw [h, F.map_id]
    rfl
  have he := coeff_natural F f e (unitForm F)
  rw [hf] at he
  change coeff F (𝟙_ C) e ((unitForm F).comp (r • LinearMap.id)) =
    coeff F (𝟙_ C) (r • e) (unitForm F) at he
  rw [LinearMap.comp_smul, LinearMap.comp_id] at he
  change coeff F (𝟙_ C) (unitVector F r) (unitForm F) =
    r • coeff F (𝟙_ C) e (unitForm F)
  have hv : unitVector F r = r • e := by
    change (ε F).hom r = r • (ε F).hom 1
    rw [← map_smul]
    simp [smul_eq_mul]
  rw [hv, ← he]
  exact map_smul (coeffLinear F (𝟙_ C) e) r (unitForm F)


section Transition
open scoped ChangeOfRings
open ModuleCat


noncomputable def transitionFromBasis (X : C) {ι : Type} [Fintype ι]
    (e : Module.Basis ι K (F.obj X)) :
    F.obj X ⟶ (restrictScalars (leftScalar F)).obj (((extendScalars (rightScalar F))).obj (F.obj X)) :=
  ofHom (Y := (restrictScalars (leftScalar F)).obj (((extendScalars (rightScalar F))).obj (F.obj X)))
    { toFun x := ∑ i, coeff F X x (e.coord i) ⊗ₜ[K, rightScalar F] e i
      map_add' x y := by
        change (∑ i, coeff F X (x + y) (e.coord i) ⊗ₜ[K, rightScalar F] e i) = _
        simp only [coeff_add_vec, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rfl
      map_smul' c x := by
        change (∑ i, coeff F X (c • x) (e.coord i) ⊗ₜ[K, rightScalar F] e i) =
          leftScalar F c • ((∑ i, coeff F X x (e.coord i) ⊗ₜ[K, rightScalar F] e i) :
            ((extendScalars (rightScalar F))).obj (F.obj X))
        erw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun c : (Coefficients F) => c ⊗ₜ[K, rightScalar F] e i)
          (leftScalar_mul_coeff F c X x (e.coord i)).symm }

noncomputable def transition (X : C) [FiniteDimensional K (F.obj X)] :
    ((extendScalars (leftScalar F))).obj (F.obj X) ⟶ ((extendScalars (rightScalar F))).obj (F.obj X) :=
  (ExtendRestrictScalarsAdj.homEquiv (leftScalar F)).symm
    (transitionFromBasis F X (Module.finBasis K (F.obj X)))

theorem transition_tmul (X : C) [FiniteDimensional K (F.obj X)] (a : (Coefficients F)) (x : F.obj X) :
    transition F X (a ⊗ₜ[K, leftScalar F] x) =
      ∑ i, (a * coeff F X x ((Module.finBasis K (F.obj X)).coord i)) ⊗ₜ[K, rightScalar F]
        (Module.finBasis K (F.obj X)) i := by
  let e := Module.finBasis K (F.obj X)
  letI : Module K (((extendScalars (rightScalar F))).obj (F.obj X)) :=
    Module.compHom (((extendScalars (rightScalar F))).obj (F.obj X)) (leftScalar F)
  change ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars (leftScalar F)
    (transitionFromBasis F X e) (a ⊗ₜ[K, leftScalar F] x) = _
  erw [ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply, TensorProduct.lift.tmul]
  change a • ((∑ i, coeff F X x (e.coord i) ⊗ₜ[K, rightScalar F] e i) :
    ((extendScalars (rightScalar F))).obj (F.obj X)) = _
  erw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ExtendScalars.smul_tmul (rightScalar F) a _ _

noncomputable def evaluateForm {V : ModuleCat K} (φ : Module.Dual K V) :
    ((extendScalars (rightScalar F))).obj V ⟶ ModuleCat.of (Coefficients F) (Coefficients F) :=
  ((extendScalars (rightScalar F))).map (ofHom (Y := ModuleCat.of K K) φ) ≫ η (extendScalars (rightScalar F))

@[simp] theorem evaluateForm_tmul {V : ModuleCat K} (φ : Module.Dual K V) (a : (Coefficients F)) (v : V) :
    evaluateForm F φ (a ⊗ₜ[K, rightScalar F] v) = a * rightScalar F (φ v) := by
  change (η (extendScalars (rightScalar F))).hom (((extendScalars (rightScalar F))).map (ofHom (Y := ModuleCat.of K K) φ)
    (a ⊗ₜ[K, rightScalar F] v)) = _
  rw [ExtendScalars.map_tmul]
  change rightScalar F (φ v) * a = _
  exact mul_comm _ _

theorem form_basis_sum {V : ModuleCat K} {ι : Type} [Fintype ι]
    (e : Module.Basis ι K V) (φ : Module.Dual K V) :
    (∑ i, φ (e i) • e.coord i) = φ := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm (φ _)]
  have h := congrArg (fun w => φ w) (e.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] at h ⊢
  exact h

theorem evaluateForm_transition (X : C) [FiniteDimensional K (F.obj X)]
    (a : (Coefficients F)) (x : F.obj X) (φ : Module.Dual K (F.obj X)) :
    evaluateForm F φ (transition F X (a ⊗ₜ[K, leftScalar F] x)) = a * coeff F X x φ := by
  rw [transition_tmul]
  let e := Module.finBasis K (F.obj X)
  change (evaluateForm F φ).hom (∑ i, (a * coeff F X x (e.coord i)) ⊗ₜ[K, rightScalar F] e i) = _
  erw [map_sum (evaluateForm F φ).hom]
  change (∑ i, evaluateForm F φ _) = _
  calc
    _ = ∑ i, a * (coeff F X x (e.coord i) * rightScalar F (φ (e i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (evaluateForm_tmul F φ _ _).trans (mul_assoc _ _ _)
    _ = _ := ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [mul_comm (coeff F X x _), rightScalar_mul_coeff]
  change (∑ i, coeffLinear F X x (φ (e i) • e.coord i)) = _
  rw [← map_sum, form_basis_sum]
  rfl

theorem evaluateForm_comp {V W : ModuleCat K} (g : V ⟶ W) (φ : Module.Dual K W) :
    ((extendScalars (rightScalar F))).map g ≫ evaluateForm F φ = evaluateForm F (φ.comp g.hom) := by
  apply ExtendScalars.hom_ext
  intro v
  change evaluateForm F φ (((extendScalars (rightScalar F))).map g ((1 : (Coefficients F)) ⊗ₜ[K, rightScalar F] v)) = _
  erw [ExtendScalars.map_tmul, evaluateForm_tmul]

theorem evaluateBasisForm_ext {V : ModuleCat K} {ι : Type} [DecidableEq ι]
    (e : Module.Basis ι K V) {z z' : ((extendScalars (rightScalar F))).obj V}
    (h : ∀ i, evaluateForm F (e.coord i) z = evaluateForm F (e.coord i) z') :
    z = z' := by
  letI : Module K (Coefficients F) := Module.compHom (Coefficients F) (rightScalar F)
  change (Coefficients F) ⊗[K] V at z z'
  let l := TensorProduct.equivFinsuppOfBasisRight (M := (Coefficients F)) e
  apply l.injective
  ext i
  have he (v : (Coefficients F) ⊗[K] V) : l v i = evaluateForm F (e.coord i) v := by
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, Finsupp.zero_apply]
      exact (map_zero (evaluateForm F (e.coord i)).hom).symm
    | add x y hx hy =>
      rw [map_add, Finsupp.add_apply, hx, hy]
      exact (map_add (evaluateForm F (e.coord i)).hom x y).symm
    | tmul a v =>
      calc
        _ = (e.coord i v) • a := by
          exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply e a v i
        _ = _ := by
          have h := evaluateForm_tmul F (e.coord i) a v
          exact (mul_comm _ _).trans h.symm
  rw [he, he, h]

theorem evaluateForm_ext {V : ModuleCat K} [FiniteDimensional K V]
    {z z' : ((extendScalars (rightScalar F))).obj V} (h : ∀ φ : Module.Dual K V, evaluateForm F φ z = evaluateForm F φ z') :
    z = z' :=
  evaluateBasisForm_ext F (Module.finBasis K V) (fun i => h _)

theorem transition_natural [∀ X, FiniteDimensional K (F.obj X)] {X Y : C} (g : X ⟶ Y) :
    ((extendScalars (leftScalar F))).map (F.map g) ≫ transition F Y = transition F X ≫ ((extendScalars (rightScalar F))).map (F.map g) := by
  apply ExtendScalars.hom_ext
  intro x
  apply evaluateForm_ext F
  intro φ
  change evaluateForm F φ (transition F Y (((extendScalars (leftScalar F))).map (F.map g)
    ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] x))) = evaluateForm F φ
      (((extendScalars (rightScalar F))).map (F.map g) (transition F X ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] x)))
  erw [ExtendScalars.map_tmul, evaluateForm_transition]
  have h := ConcreteCategory.congr_hom (evaluateForm_comp F (F.map g) φ)
    (transition F X ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] x))
  erw [h, evaluateForm_transition, coeff_natural]

noncomputable def transitionNat [∀ X, FiniteDimensional K (F.obj X)] : F ⋙ (extendScalars (leftScalar F)) ⟶ F ⋙ (extendScalars (rightScalar F)) where
  app X := transition F X
  naturality {X Y} g := transition_natural F g

set_option maxHeartbeats 800000 in
theorem stableRange_coeff_zero [∀ X, FiniteDimensional K (F.obj X)]
    (X : C) {V : ModuleCat K} (i : V ⟶ F.obj X) (θ : ((extendScalars (leftScalar F))).obj V ⟶ ((extendScalars (rightScalar F))).obj V)
    (h : ((extendScalars (leftScalar F))).map i ≫ transition F X = θ ≫ ((extendScalars (rightScalar F))).map i)
    (x : F.obj X) (hx : x ∈ LinearMap.range i.hom)
    (φ : Module.Dual K (F.obj X)) (hφ : φ ∈ (LinearMap.range i.hom).dualAnnihilator) :
    coeff F X x φ = 0 := by
  obtain ⟨v, rfl⟩ := hx
  have hz : φ.comp i.hom = 0 := by
    ext w
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ (LinearMap.mem_range_self _ _)
  have he : evaluateForm F (0 : Module.Dual K V) = 0 := by
    apply ExtendScalars.hom_ext
    intro w
    calc
      _ = (1 : (Coefficients F)) * rightScalar F ((0 : Module.Dual K V) w) := evaluateForm_tmul F _ _ _
      _ = _ := by
        change (1 : (Coefficients F)) * rightScalar F ((0 : Module.Dual K V) w) = 0
        simp
  have hv := ConcreteCategory.congr_hom (congrArg (fun m => m ≫ evaluateForm F φ) h)
    ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] v)
  change evaluateForm F φ (transition F X (((extendScalars (leftScalar F))).map i ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] v))) =
    ((((extendScalars (rightScalar F))).map i ≫ evaluateForm F φ) : ((extendScalars (rightScalar F))).obj V ⟶ ModuleCat.of (Coefficients F) (Coefficients F))
      (θ ((1 : (Coefficients F)) ⊗ₜ[K, leftScalar F] v)) at hv
  erw [ExtendScalars.map_tmul, evaluateForm_transition, evaluateForm_comp, hz, he] at hv
  change (1 : (Coefficients F)) * coeff F X (i.hom v) φ = 0 at hv
  simpa only [one_mul] using hv

theorem stableRange_lifts [∀ X, FiniteDimensional K (F.obj X)]
    (X : C) {V : ModuleCat K} (i : V ⟶ F.obj X) (θ : ((extendScalars (leftScalar F))).obj V ⟶ ((extendScalars (rightScalar F))).obj V)
    (h : ((extendScalars (leftScalar F))).map i ≫ transition F X = θ ≫ ((extendScalars (rightScalar F))).map i) :
    ∃ (Y : C) (f : Y ⟶ X), LinearMap.range (F.map f).hom = LinearMap.range i.hom :=
  exists_map_range_eq F X _ (fun x hx φ hφ => stableRange_coeff_zero F X i θ h x hx φ hφ)

theorem extension_tensor_tmul (s : K →+* (Coefficients F)) (V W : ModuleCat K)
    (a b : (Coefficients F)) (v : V) (w : W) :
    (μ (extendScalars s) V W).hom ((a ⊗ₜ[K, s] v) ⊗ₜ[(Coefficients F)] (b ⊗ₜ[K, s] w)) =
      (a * b) ⊗ₜ[K, s] (v ⊗ₜ[K] w) := by
  letI : Algebra K (Coefficients F) := s.toAlgebra
  have h := TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul (R := K) (A := (Coefficients F)) v w a b
  exact h

theorem form_tensor_eval (X Y : C) (φ : Module.Dual K (F.obj X))
    (ψ : Module.Dual K (F.obj Y)) (u : ((extendScalars (rightScalar F))).obj (F.obj X)) (v : ((extendScalars (rightScalar F))).obj (F.obj Y)) :
    evaluateForm F (tensorForm F φ ψ)
      (((extendScalars (rightScalar F))).map (μ F X Y) ((μ (extendScalars (rightScalar F)) (F.obj X) (F.obj Y)).hom (u ⊗ₜ[(Coefficients F)] v))) =
      evaluateForm F φ u * evaluateForm F ψ v := by
  let m := (evaluateForm F (tensorForm F φ ψ)).hom.comp
    ((((extendScalars (rightScalar F))).map (μ F X Y)).hom.comp (μ (extendScalars (rightScalar F)) (F.obj X) (F.obj Y)).hom)
  change m (u ⊗ₜ[(Coefficients F)] v) = (evaluateForm F φ).hom u * (evaluateForm F ψ).hom v
  letI : Module K (Coefficients F) := Module.compHom (Coefficients F) (rightScalar F)
  change (Coefficients F) ⊗[K] (F.obj X : Type a) at u
  change (Coefficients F) ⊗[K] (F.obj Y : Type a) at v
  induction u using TensorProduct.induction_on with
  | zero =>
    erw [TensorProduct.zero_tmul, map_zero, zero_mul]
  | add u u' hu hu' =>
    erw [TensorProduct.add_tmul, map_add, map_add, hu, hu', add_mul]
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, mul_zero]
    | add v v' hv hv' =>
      erw [TensorProduct.tmul_add, map_add, map_add, hv, hv', mul_add]
    | tmul b y =>
      change evaluateForm F (tensorForm F φ ψ) (((extendScalars (rightScalar F))).map (μ F X Y)
        ((μ (extendScalars (rightScalar F)) (F.obj X) (F.obj Y)).hom ((a ⊗ₜ[K, rightScalar F] x) ⊗ₜ[(Coefficients F)]
          (b ⊗ₜ[K, rightScalar F] y)))) =
        evaluateForm F φ (a ⊗ₜ[K, rightScalar F] x) *
        evaluateForm F ψ (b ⊗ₜ[K, rightScalar F] y)
      erw [extension_tensor_tmul, ExtendScalars.map_tmul, evaluateForm_tmul]
      change (a * b) * rightScalar F (tensorForm F φ ψ (tensorVector F x y)) = _
      erw [tensorForm_vector, map_mul, evaluateForm_tmul F φ a x, evaluateForm_tmul F ψ b y]
      ring

theorem form_tensor_ext (X Y : C) [FiniteDimensional K (F.obj X)]
    [FiniteDimensional K (F.obj Y)] (u v : ((extendScalars (rightScalar F))).obj (F.obj (X ⊗ Y)))
    (h : ∀ φ ψ, evaluateForm F (tensorForm F φ ψ) u =
      evaluateForm F (tensorForm F φ ψ) v) : u = v := by
  let b := Module.finBasis K (F.obj X)
  let c := Module.finBasis K (F.obj Y)
  let e := (b.tensorProduct c).map ((Functor.Monoidal.μIso F X Y).toLinearEquiv)
  apply evaluateBasisForm_ext F e
  intro i
  have hei : e.coord i = tensorForm F (b.coord i.1) (c.coord i.2) := by
    apply tensorVector_ext F
    intro x y
    rw [tensorForm_vector]
    change e.repr (tensorVector F x y) i = b.repr x i.1 * c.repr y i.2
    have hh := Module.Basis.tensorProduct_repr_tmul_apply b c x y i.1 i.2
    let m := (Functor.Monoidal.μIso F X Y).toLinearEquiv
    change (b.tensorProduct c).repr (m.symm (m (x ⊗ₜ[K] y))) i =
      b.repr x i.1 * c.repr y i.2
    rw [LinearEquiv.symm_apply_apply]
    simpa [smul_eq_mul, mul_comm] using hh
  rw [hei]
  exact h _ _

theorem transition_unit [∀ X, FiniteDimensional K (F.obj X)] :
    ε (F ⋙ (extendScalars (leftScalar F))) ≫ transition F (𝟙_ C) = ε (F ⋙ (extendScalars (rightScalar F))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply evaluateForm_ext F
  intro φ
  change evaluateForm F φ (transition F (𝟙_ C) (a ⊗ₜ[K, leftScalar F] unitVector F 1)) =
    evaluateForm F φ (a ⊗ₜ[K, rightScalar F] unitVector F 1)
  erw [evaluateForm_transition, evaluateForm_tmul]
  congr 1
  change coeff F (𝟙_ C) (unitVector F 1) φ = φ (unitVector F 1) • (1 : (Coefficients F))
  have he : φ = φ (unitVector F 1) • unitForm F := by
    ext x
    have hx : unitVector F (unitForm F x) = x :=
      ConcreteCategory.congr_hom (Functor.Monoidal.η_ε F) x
    have hm : unitVector F (unitForm F x) = unitForm F x • unitVector F 1 := by
      change (ε F).hom (unitForm F x) = unitForm F x • (ε F).hom 1
      rw [← map_smul]
      simp [smul_eq_mul]
    change φ x = φ (unitVector F 1) * unitForm F x
    have eq : x = unitForm F x • unitVector F 1 := hx.symm.trans hm
    calc
      φ x = φ (unitForm F x • unitVector F 1) := congrArg (fun w => φ w) eq
      _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]
  change coeffLinear F (𝟙_ C) (unitVector F 1) φ =
    φ (unitVector F 1) • coeffLinear F (𝟙_ C) (unitVector F 1) (unitForm F)
  rw [← map_smul, ← he]

set_option maxHeartbeats 1500000 in
theorem transition_tensor [∀ X, FiniteDimensional K (F.obj X)] (X Y : C) :
    μ (F ⋙ (extendScalars (leftScalar F))) X Y ≫ transition F (X ⊗ Y) =
      (transition F X ⊗ₘ transition F Y) ≫ μ (F ⋙ (extendScalars (rightScalar F))) X Y := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u v
  let m := (transition F (X ⊗ Y)).hom.comp (μ (F ⋙ (extendScalars (leftScalar F))) X Y).hom
  let n := (μ (F ⋙ (extendScalars (rightScalar F))) X Y).hom.comp (transition F X ⊗ₘ transition F Y).hom
  change m (u ⊗ₜ[(Coefficients F)] v) = n (u ⊗ₜ[(Coefficients F)] v)
  letI : Module K (Coefficients F) := Module.compHom (Coefficients F) (leftScalar F)
  change (Coefficients F) ⊗[K] (F.obj X : Type a) at u
  change (Coefficients F) ⊗[K] (F.obj Y : Type a) at v
  induction u using TensorProduct.induction_on with
  | zero => erw [TensorProduct.zero_tmul, map_zero]
  | add u u' hu hu' => erw [TensorProduct.add_tmul, map_add, map_add, hu, hu']
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => erw [TensorProduct.tmul_zero, map_zero]
    | add v v' hv hv' => erw [TensorProduct.tmul_add, map_add, map_add, hv, hv']
    | tmul b y =>
      change _ = _
      apply form_tensor_ext F X Y
      intro φ ψ
      change evaluateForm F (tensorForm F φ ψ) (transition F (X ⊗ Y)
        (((extendScalars (leftScalar F))).map (μ F X Y) ((μ (extendScalars (leftScalar F)) (F.obj X) (F.obj Y)).hom
          ((a ⊗ₜ[K, leftScalar F] x) ⊗ₜ[(Coefficients F)] (b ⊗ₜ[K, leftScalar F] y))))) =
        evaluateForm F (tensorForm F φ ψ) (((extendScalars (rightScalar F))).map (μ F X Y) ((μ (extendScalars (rightScalar F)) (F.obj X) (F.obj Y)).hom
          ((transition F X (a ⊗ₜ[K, leftScalar F] x)) ⊗ₜ[(Coefficients F)]
            (transition F Y (b ⊗ₜ[K, leftScalar F] y)))))
      erw [extension_tensor_tmul, ExtendScalars.map_tmul, evaluateForm_transition,
        form_tensor_eval, evaluateForm_transition, evaluateForm_transition]
      change (a * b) * coeff F (X ⊗ Y) (tensorVector F x y) (tensorForm F φ ψ) =
        (a * coeff F X x φ) * (b * coeff F Y y ψ)
      rw [← coeffMul_apply]
      change a * b * (coeff F X x φ * coeff F Y y ψ) = _
      ring

instance transitionNat_monoidal [∀ X, FiniteDimensional K (F.obj X)] :
    (transitionNat F).IsMonoidal where
  unit := transition_unit F
  tensor := transition_tensor F

theorem image_range [PreservesFiniteColimits F] (X Y : C) (f : Y ⟶ X) :
    LinearMap.range (F.map (Abelian.image.ι f)).hom = LinearMap.range (F.map f).hom := by
  let p := F.map (Abelian.factorThruImage f)
  let j := F.map (Abelian.image.ι f)
  have he : Epi p := F.map_epi _
  have hs := ModuleCat.epi_iff_surjective p |>.1 he
  have hh : p ≫ j = F.map f := by
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp, Abelian.image.fac]
  rw [← hh]
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hs y
    exact ⟨z, congrArg j.hom hz⟩
  · exact LinearMap.range_comp_le_range _ _

def sameRangeEquiv {V : ModuleCat K} {U W : Submodule K V} (h : U = W) :
    U ≃ₗ[K] W := h ▸ LinearEquiv.refl K U

theorem sameRangeEquiv_val {V : ModuleCat K} {U W : Submodule K V}
    (h : U = W) (x : U) : ((sameRangeEquiv h x : W) : V) = x := by
  cases h
  rfl

noncomputable def rangeIso {V W Z : ModuleCat K} (f : V ⟶ Z) (g : W ⟶ Z)
    (hf : Function.Injective f.hom) (hg : Function.Injective g.hom)
    (h : LinearMap.range f.hom = LinearMap.range g.hom) : V ≅ W :=
  ((LinearEquiv.ofInjective f.hom hf).trans
    ((sameRangeEquiv h).trans (LinearEquiv.ofInjective g.hom hg).symm)).toModuleIso

theorem rangeIso_fac {V W Z : ModuleCat K} (f : V ⟶ Z) (g : W ⟶ Z)
    (hf : Function.Injective f.hom) (hg : Function.Injective g.hom)
    (h : LinearMap.range f.hom = LinearMap.range g.hom) :
    (rangeIso f g hf hg h).hom ≫ g = f := by
  ext x
  let l := LinearEquiv.ofInjective g.hom hg
  let u := sameRangeEquiv h (LinearEquiv.ofInjective f.hom hf x)
  change g.hom (l.symm u) = f.hom x
  have he := congrArg Subtype.val (l.apply_symm_apply u)
  exact he.trans (sameRangeEquiv_val h (LinearEquiv.ofInjective f.hom hf x))

theorem baseChangeFlat (s : K →+* (Coefficients F)) : PreservesFiniteLimits (extendScalars.{a,a,a} s) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.Flat.of_isField (Field.toIsField K) s)

theorem subobject_lift [PreservesFiniteColimits F] [∀ X, FiniteDimensional K (F.obj X)]
    (X : C) {V : ModuleCat K} (i : V ⟶ F.obj X) [Mono i]
    (θ : ((extendScalars (leftScalar F))).obj V ⟶ ((extendScalars (rightScalar F))).obj V) (h : ((extendScalars (leftScalar F))).map i ≫ transition F X = θ ≫ ((extendScalars (rightScalar F))).map i) :
    ∃ (Y : C) (f : Y ⟶ X) (e : F.obj Y ≅ V),
      e.hom ≫ i = F.map f ∧ ((extendScalars (leftScalar F))).map e.hom ≫ θ = transition F Y ≫ ((extendScalars (rightScalar F))).map e.hom := by
  obtain ⟨Z, g, hg⟩ := stableRange_lifts F X i θ h
  let f := Abelian.image.ι g
  have hf : Mono (F.map f) := F.map_mono f
  have hi := ModuleCat.mono_iff_injective i |>.1 (inferInstance : Mono i)
  have hfi := ModuleCat.mono_iff_injective (F.map f) |>.1 hf
  let e := rangeIso (F.map f) i hfi hi ((image_range F X Z g).trans hg)
  have he : e.hom ≫ i = F.map f := rangeIso_fac _ _ _ _ _
  refine ⟨_, f, e, he, ?_⟩
  letI : PreservesFiniteLimits (extendScalars (rightScalar F)) := baseChangeFlat F (rightScalar F)
  letI : Mono (((extendScalars (rightScalar F))).map i) := ((extendScalars (rightScalar F))).map_mono i
  apply (cancel_mono (((extendScalars (rightScalar F))).map i)).1
  rw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, he,
    transition_natural, Category.assoc, ← Functor.map_comp, he]

theorem full_transition [PreservesFiniteColimits F] [F.ReflectsIsomorphisms]
    [∀ X, FiniteDimensional K (F.obj X)]
    (X Y : C) (g : F.obj X ⟶ F.obj Y)
    (hg : ((extendScalars (leftScalar F))).map g ≫ transition F Y = transition F X ≫ ((extendScalars (rightScalar F))).map g) :
    ∃ f : X ⟶ Y, F.map f = g := by
  letI : PreservesFiniteLimits (extendScalars (leftScalar F)) := baseChangeFlat F (leftScalar F)
  letI : PreservesFiniteLimits (extendScalars (rightScalar F)) := baseChangeFlat F (rightScalar F)
  letI : ((extendScalars (leftScalar F))).Additive := ((extendScalars (leftScalar F))).additive_of_preserves_binary_products
  letI : ((extendScalars (rightScalar F))).Additive := ((extendScalars (rightScalar F))).additive_of_preserves_binary_products
  let j : F.obj X ⟶ F.obj (X ⊞ Y) := F.map biprod.inl + g ≫ F.map biprod.inr
  have hj₁ : j ≫ F.map (biprod.fst : X ⊞ Y ⟶ X) = 𝟙 _ := by
    dsimp [j]
    rw [Preadditive.add_comp, Category.assoc, ← F.map_comp, ← F.map_comp]
    simp
  have hj₂ : j ≫ F.map (biprod.snd : X ⊞ Y ⟶ Y) = g := by
    dsimp [j]
    rw [Preadditive.add_comp, Category.assoc, ← F.map_comp, ← F.map_comp]
    simp
  haveI : Mono j := mono_of_mono_fac hj₁
  have hj : ((extendScalars (leftScalar F))).map j ≫ transition F (X ⊞ Y) =
      transition F X ≫ ((extendScalars (rightScalar F))).map j := by
    dsimp [j]
    rw [((extendScalars (leftScalar F))).map_add, ((extendScalars (rightScalar F))).map_add, ((extendScalars (leftScalar F))).map_comp, ((extendScalars (rightScalar F))).map_comp,
      Preadditive.add_comp, Preadditive.comp_add, transition_natural, Category.assoc,
      transition_natural, ← Category.assoc (((extendScalars (leftScalar F))).map g), hg, Category.assoc]
  obtain ⟨Z, f, e, he, _⟩ := subobject_lift F (X ⊞ Y) j (transition F X) hj
  let p : Z ⟶ X := f ≫ biprod.fst
  let q : Z ⟶ Y := f ≫ biprod.snd
  have hp : F.map p = e.hom := by
    change F.map (f ≫ biprod.fst) = _
    rw [F.map_comp, ← he, Category.assoc, hj₁, Category.comp_id]
  have hq : F.map q = e.hom ≫ g := by
    change F.map (f ≫ biprod.snd) = _
    rw [F.map_comp, ← he, Category.assoc, hj₂]
  haveI : IsIso (F.map p) := by rw [hp]; infer_instance
  haveI : IsIso p := isIso_of_reflects_iso _ F
  refine ⟨inv p ≫ q, ?_⟩
  rw [← cancel_epi (F.map p), ← F.map_comp, IsIso.hom_inv_id_assoc, hq, hp]


section TransitionIso

variable [RightRigidCategory C] [∀ X, FiniteDimensional K (F.obj X)]

noncomputable def transitionIso : F ⋙ (extendScalars (leftScalar F)) ≅ F ⋙ (extendScalars (rightScalar F)) :=
  NatIso.ofComponents (isoOfMonoidalNat _ _ (transitionNat F))
    (fun f => (transitionNat F).naturality f)

theorem transitionIso_hom : (transitionIso F).hom = transitionNat F := by
  ext X
  rfl

instance transitionIso_monoidal : (transitionIso F).hom.IsMonoidal := by
  rw [transitionIso_hom]
  exact transitionNat_monoidal F

end TransitionIso

end Transition

end
end Scalars

end Braided

end Mo498243.S140

namespace Mo498243.S140

open CategoryTheory CategoryTheory.Limits MonoidalCategory ModuleCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Mo498243

universe b c d

set_option maxHeartbeats 2400000 in
theorem reconstructEmbedding (k : Type b) [Field k]
    (C : Type c) [Category.{d} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]
    (K : Type (max b c d)) [Field K] [Algebra k K]
    (F : C ⥤ FGModuleCat.{max b c d} K) [F.Faithful] [F.Braided]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hScalars : ∀ (X Y : C) (a : k) (f : X ⟶ Y),
      F.map (a • f) = algebraMap k K a • F.map f)
    (hUnit : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C))) :
    ∃ (D : Type (max b c d)) (_ : Category.{max b c d} D) (_ : Abelian D)
      (_ : Linear k D) (_ : MonoidalCategory D) (_ : SymmetricCategory D) (I : C ⥤ D),
      OMA.S_mo_498243.IsTannakian k D ∧ OMA.S_mo_498243.IsHereditary D ∧
        OMA.S_mo_498243.IsTannakianEmbedding k I := by
  letI : F.Linear k := ⟨fun f r => hScalars _ _ r f⟩
  let G := F ⋙ (rankEquivalence K).inverse
  let E := rankModuleInclusion K
  let P := G ⋙ E
  letI : G.Braided := by dsimp [G]; infer_instance
  letI : G.Faithful := by dsimp [G]; infer_instance
  letI : G.Linear k := by dsimp [G]; infer_instance
  letI : PreservesFiniteLimits G :=
    comp_preservesFiniteLimits F (rankEquivalence K).inverse
  letI : PreservesFiniteLimits E :=
    comp_preservesFiniteLimits (rankVectInclusion K) (fgInclusion K)
  letI : PreservesFiniteColimits G :=
    comp_preservesFiniteColimits F (rankEquivalence K).inverse
  letI : PreservesFiniteColimits E :=
    comp_preservesFiniteColimits (rankVectInclusion K) (fgInclusion K)
  letI : P.Braided := by dsimp [P, E]; infer_instance
  letI : P.Faithful := by dsimp [P, E]; infer_instance
  letI : P.Linear k := by dsimp [P, E]; infer_instance
  letI : PreservesFiniteLimits P := comp_preservesFiniteLimits G E
  letI : PreservesFiniteColimits P := comp_preservesFiniteColimits G E
  letI : ∀ X, FiniteDimensional K (P.obj X) := fun X =>
    inferInstanceAs (Module.Finite K (((rankVectInclusion K).obj (G.obj X)).obj))
  letI : P.Additive := P.additive_of_preserves_binary_products
  letI : CommRing (Coefficients P) := coeffRing P
  let sl := leftScalar P
  let sr := rightScalar P
  letI : Algebra k (Coefficients P) := (sl.comp (algebraMap k K)).toAlgebra
  have hsl (r : k) : sl (algebraMap k K r) = algebraMap k (Coefficients P) r := rfl
  have hsr (r : k) : sr (algebraMap k K r) = algebraMap k (Coefficients P) r := by
    have hap := scalarAgreement P
      (fun {_ _} a f => congrArg ModuleCat.Hom.hom (P.map_smul a f)) r
    exact hap.symm.trans (hsl r)
  let EL := extendScalars.{max b c d, max b c d, max b c d} sl
  let ER := extendScalars.{max b c d, max b c d, max b c d} sr
  letI : EL.Linear k := extendLinear k sl hsl
  letI : ER.Linear k := extendLinear k sr hsr
  letI : PreservesFiniteLimits EL := baseChangeFlat P sl
  letI : PreservesFiniteLimits ER := baseChangeFlat P sr
  letI : PreservesFiniteColimits EL := by
    change PreservesFiniteColimits (extendScalars.{max b c d, max b c d, max b c d} sl)
    infer_instance
  letI : PreservesFiniteColimits ER := by
    change PreservesFiniteColimits (extendScalars.{max b c d, max b c d, max b c d} sr)
    infer_instance
  let L := E ⋙ EL
  let R := E ⋙ ER
  letI : L.Braided := by dsimp [L, E, EL]; infer_instance
  letI : R.Braided := by dsimp [R, E, ER]; infer_instance
  letI : L.Linear k := by dsimp only [L, E]; infer_instance
  letI : R.Linear k := by dsimp only [R, E]; infer_instance
  letI : PreservesFiniteLimits L := comp_preservesFiniteLimits E EL
  letI : PreservesFiniteLimits R := comp_preservesFiniteLimits E ER
  letI : PreservesFiniteColimits L := comp_preservesFiniteColimits E EL
  letI : PreservesFiniteColimits R := comp_preservesFiniteColimits E ER
  letI : L.Additive := L.additive_of_preserves_binary_products
  letI : R.Additive := R.additive_of_preserves_binary_products
  let ω : P ⋙ EL ≅ P ⋙ ER := transitionIso P
  letI : ω.hom.IsMonoidal := transitionIso_monoidal P
  let τ : G ⋙ L ≅ G ⋙ R :=
    (Functor.associator G E EL).symm ≪≫ ω ≪≫ Functor.associator G E ER
  letI : τ.hom.IsMonoidal := by
    dsimp only [τ, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hτ (X : C) : (τ.app X).hom = transition P X := by
    simp only [τ, ω, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, transitionIso_hom,
      Category.id_comp, Category.comp_id]
    rfl
  let D := IsoData L R
  let I := IsoData.lift G τ
  let U := IsoData.forget L R
  letI : Abelian D := inferInstanceAs (Abelian (IsoData L R))
  letI : Linear k D := inferInstanceAs (Linear k (IsoData L R))
  letI : MonoidalCategory D := inferInstanceAs (MonoidalCategory (IsoData L R))
  letI : SymmetricCategory D := inferInstanceAs (SymmetricCategory (IsoData L R))
  have hFull : I.FullyFaithful := IsoData.fullyFaithfulLift G τ (by
    intro X Y g hg
    change EL.map (E.map g) ≫ (τ.app Y).hom = (τ.app X).hom ≫ ER.map (E.map g) at hg
    rw [hτ, hτ] at hg
    obtain ⟨f, hf⟩ := full_transition P X Y (E.map g) hg
    exact ⟨f, E.map_injective hf⟩)
  letI : I.Full := hFull.full
  letI : I.Braided := inferInstanceAs ((IsoData.lift G τ).Braided)
  letI : PreservesFiniteLimits I := inferInstanceAs (PreservesFiniteLimits (IsoData.lift G τ))
  letI : PreservesFiniteColimits I := inferInstanceAs (PreservesFiniteColimits (IsoData.lift G τ))
  letI : I.Additive := I.additive_of_preserves_binary_products
  letI : I.Linear k := ⟨fun f r => IsoData.Hom.ext _ _ (by
    change G.map (r • f) = r • G.map f
    exact G.map_smul r f)⟩
  have hs : ∀ (X : C) (Y : D) (i : Y ⟶ I.obj X) [Mono i], I.essImage Y := by
    intro X Y i hi
    let j : E.obj Y.obj ⟶ P.obj X := E.map i.hom
    letI : Mono (U.map i) := U.map_mono i
    letI : Mono j := E.map_mono (U.map i)
    have hc : EL.map j ≫ transition P X = Y.transition.hom ≫ ER.map j := by
      rw [← hτ]
      exact i.comm
    obtain ⟨Z, f, e, hf, he⟩ := subobject_lift P X j Y.transition.hom hc
    let e' : G.obj Z ≅ Y.obj := E.preimageIso e
    refine ⟨Z, ⟨IsoData.mkIso e' ?_⟩⟩
    change EL.map (E.map e'.hom) ≫ Y.transition.hom = (τ.app Z).hom ≫ ER.map (E.map e'.hom)
    rw [hτ]
    simpa [e'] using he
  let T := U ⋙ rankVectInclusion K
  letI : T.Braided := by dsimp only [T, U]; infer_instance
  letI : T.Faithful := by dsimp only [T, U]; infer_instance
  letI : T.Linear k := by dsimp only [T, U]; infer_instance
  letI : PreservesFiniteLimits T := comp_preservesFiniteLimits U (rankVectInclusion K)
  letI : PreservesFiniteColimits T := comp_preservesFiniteColimits U (rankVectInclusion K)
  letI : RightRigidCategory D := inferInstanceAs (RightRigidCategory (IsoData L R))
  letI : MonoidalPreadditive D := inferInstanceAs (MonoidalPreadditive (IsoData L R))
  letI : MonoidalLinear k D := inferInstanceAs (MonoidalLinear k (IsoData L R))
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, I,
    ⟨⟨BraidedCategory.rigidCategoryOfRightRigidCategory (C := D)⟩,
      ⟨inferInstance, inferInstance⟩, unitScalars_of_fullyFaithful k I hFull hUnit, ?_⟩,
    IsoData.hereditaryOverRankVect L R,
    ⟨⟨hFull⟩, inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance, hs,
      quotientClosed_of_subobjectClosed I hs⟩⟩
  exact ⟨K, inferInstance, inferInstance, T, inferInstance, ⟨inferInstance⟩,
    inferInstance, inferInstance, fun X Y r f => T.map_smul r f⟩

end Mo498243.S140

theorem OMA.solution : type_of% @OMA.S_mo_498243.main := by
  intro k hk C hCat hAb hLin hMon hSym hC
  obtain ⟨hRigid, hTensor, hUnit, K, hK, hAlg, F, hFaithful, hBraided,
    hLim, hColim, hScalars⟩ := hC
  letI := hRigid.some
  letI := hBraided.some
  exact Mo498243.S140.reconstructEmbedding k C K F hScalars hUnit
