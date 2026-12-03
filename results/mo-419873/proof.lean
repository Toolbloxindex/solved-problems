import OMAStatements.S_mo_419873

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w u' v'

private theorem mo419873_continuous {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D]
    (e : C ≌ D) (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w})
    (i : e.functor ⋙ G ≅ F) :
    Continuous (X := Aut G) (Y := Aut F)
      (fun a => i.conjAut
        (((Functor.whiskeringLeft C D FintypeCat.{w}).obj e.functor).mapAut G a)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro X
  have heval : Continuous (fun a : Aut G => autEmbedding G a (e.functor.obj X)) :=
    (continuous_apply (e.functor.obj X)).comp continuous_induced_dom
  have hconj : Continuous ((i.app X).conjAut :
      Aut (G.obj (e.functor.obj X)) → Aut (F.obj X)) :=
    continuous_of_discreteTopology
  exact hconj.comp heval

private theorem mo419873_autEquiv {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] [GaloisCategory C] [GaloisCategory D]
    (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w})
    [FiberFunctor F] [FiberFunctor G]
    (e : C ≌ D) (i : e.functor ⋙ G ≅ F) : Nonempty (Aut G ≃ₜ* Aut F) := by
  let precompose := (Functor.whiskeringLeft C D FintypeCat.{w}).obj e.functor
  let whisker : Aut G ≃* Aut (e.functor ⋙ G) :=
    MulEquiv.ofBijective (precompose.mapAut G)
      ((Functor.FullyFaithful.ofFullyFaithful precompose).isoEquiv (X := G) (Y := G)).bijective
  let equiv : Aut G ≃* Aut F := whisker.trans i.conjAut
  have hc : Continuous equiv := mo419873_continuous e F G i
  refine ⟨{ toMulEquiv := equiv, continuous_toFun := hc, continuous_invFun := ?_ }⟩
  apply (hc.isClosedEmbedding equiv.injective).isEmbedding.continuous_iff.mpr
  change Continuous (fun x : Aut F => equiv (equiv.symm x))
  have hcomp : (fun x : Aut F => equiv (equiv.symm x)) = id := by
    funext x
    simp only [MulEquiv.apply_symm_apply, id_eq]
  rw [hcomp]
  exact continuous_id

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e i
    exact mo419873_autEquiv F G e i
  · infer_instance
