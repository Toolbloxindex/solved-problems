module

public import TannakianConstruction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Mo498243.S140

open CategoryTheory CategoryTheory.Limits MonoidalCategory ModuleCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Mo498243

universe b c d

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 80000 in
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
  letI iBraided : I.Braided := inferInstanceAs ((IsoData.lift G τ).Braided)
  letI : I.Monoidal := iBraided.toMonoidal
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

theorem OMA.solution : @OMA.S_mo_498243.claim := by
  intro k hk C hCat hAb hLin hMon hSym hC
  obtain ⟨hRigid, hTensor, hUnit, K, hK, hAlg, F, hFaithful, hBraided,
    hLim, hColim, hScalars⟩ := hC
  letI := hRigid.some
  letI := hBraided.some
  exact Mo498243.S140.reconstructEmbedding k C K F hScalars hUnit
