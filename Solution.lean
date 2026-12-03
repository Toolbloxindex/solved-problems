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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

noncomputable abbrev mo68787Point (X : Scheme.{u}) [IsIntegral X] :=
  X.fromSpecStalk (genericPoint X)

noncomputable abbrev mo68787Push (X : Scheme.{u}) [IsIntegral X] :=
  Scheme.Modules.pushforward (mo68787Point X)

noncomputable abbrev mo68787T (X : Scheme.{u}) [IsIntegral X] :=
  tilde.functor X.functionField ⋙ mo68787Push X

noncomputable def mo68787Stalk (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) :
    ModuleCat.{u} X.functionField :=
  letI : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  ModuleCat.of X.functionField (F.presheaf.stalk (genericPoint X))

theorem mo68787_point_apply (X : Scheme.{u}) [IsIntegral X]
    (x : Spec X.functionField) : mo68787Point X x = genericPoint X := by
  have : Subsingleton (Spec X.functionField) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField X.functionField)
  rw [Subsingleton.elim x (IsLocalRing.closedPoint X.functionField)]
  exact Scheme.fromSpecStalk_closedPoint

theorem mo68787_preimage_top {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (h : genericPoint X ∈ U) : mo68787Point X ⁻¹ᵁ U = ⊤ := by
  ext x
  change mo68787Point X x ∈ U ↔ True
  rw [mo68787_point_apply]
  exact iff_true_intro h

theorem mo68787_preimage_bot {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (h : genericPoint X ∉ U) : mo68787Point X ⁻¹ᵁ U = ⊥ := by
  ext x
  change mo68787Point X x ∈ U ↔ False
  rw [mo68787_point_apply]
  exact iff_false_intro h

theorem mo68787_generic_mem {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (h : U ≠ ⊥) : genericPoint X ∈ U := by
  have hg : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
    IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ X) isClosed_univ
  apply (hg.mem_open_set_iff U.isOpen).mpr
  rw [Set.univ_inter]
  exact Set.nonempty_iff_ne_empty.mpr (fun e => h (SetLike.coe_injective e))

theorem mo68787_bot_subsingleton {X : Scheme.{u}} (F : X.Modules) :
    Subsingleton Γ(F, (⊥ : X.Opens)) := by
  constructor
  intro s t
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  exact False.elim hx

theorem mo68787_toOpen_bijective (X : Scheme.{u}) [IsIntegral X] (V : ModuleCat.{u} X.functionField)
    {U : X.Opens} (h : genericPoint X ∈ U) :
    Function.Bijective (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U)) := by
  rw [mo68787_preimage_top h]
  exact ConcreteCategory.bijective_of_isIso (tilde.toOpen V ⊤)

noncomputable def mo68787OfHom {R : Type u} [Ring R] {A B : ModuleCat.{u} R}
    (l : A →ₗ[R] B) : A ⟶ B :=
  Classical.choose (ModuleCat.hom_bijective.surjective l)

theorem mo68787_ofHom_apply {R : Type u} [Ring R] {A B : ModuleCat.{u} R}
    (l : A →ₗ[R] B) (x : A) : mo68787OfHom l x = l x :=
  DFunLike.congr_fun (Classical.choose_spec (ModuleCat.hom_bijective.surjective l)) x

noncomputable def mo68787App (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) (U : X.Opens) :
    F.val.obj (op U) ⟶ ((mo68787T X).obj (mo68787Stalk X F)).val.obj (op U) := by
  classical
  by_cases h : genericPoint X ∈ U
  · let V := mo68787Stalk X F
    let i := tilde.toOpen V (mo68787Point X ⁻¹ᵁ U)
    let g := F.presheaf.germ U (genericPoint X) h
    let A := F.val.obj (op U)
    let B := ((mo68787T X).obj (mo68787Stalk X F)).val.obj (op U)
    let l : ↑A →ₗ[↑(X.ringCatSheaf.obj.obj (op U))] ↑B :=
      { toFun := fun x => i (g x), map_add' := ?_, map_smul' := ?_ }
    exact mo68787OfHom (A := A) (B := B) l
    · intro x y
      exact (congrArg (fun z : V => i z) (map_add g.hom x y)).trans (map_add i.hom _ _)
    · intro r x
      let C := (tilde V).val.obj (op (mo68787Point X ⁻¹ᵁ U))
      let k : ↑((Spec X.functionField).ringCatSheaf.obj.obj (op (mo68787Point X ⁻¹ᵁ U))) :=
        (mo68787Point X).app U r
      change i (g (r • x)) = k • (show ↑C from i (g x))
      let t : X.functionField := X.presheaf.germ U (genericPoint X) h r
      have e : g (r • x) = t • (show ↑V from g x) :=
        PresheafOfModules.germ_smul F.val _ _ h r x
      have e' := i.hom.map_smul t (show ↑V from g x)
      refine (congrArg (fun z : V => i z) e).trans (e'.trans ?_)
      dsimp only [k, t]
      rw [Scheme.fromSpecStalk_app h]
      rfl
  · exact 0


theorem mo68787_app_apply (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) {U : X.Opens}
    (h : genericPoint X ∈ U) (x : Γ(F, U)) :
    mo68787App X F U x =
      tilde.toOpen (mo68787Stalk X F) (mo68787Point X ⁻¹ᵁ U)
        (F.presheaf.germ U (genericPoint X) h x) := by
  classical
  simp only [mo68787App, dif_pos h]
  exact mo68787_ofHom_apply
    (A := F.val.obj (op U)) (B := ((mo68787T X).obj (mo68787Stalk X F)).val.obj (op U)) _ x

noncomputable def mo68787Map (X : Scheme.{u}) [IsIntegral X] (F : X.Modules) :
    F ⟶ (mo68787T X).obj (mo68787Stalk X F) := by
  refine ⟨{app := fun U => mo68787App X F U.unop, naturality := ?_}⟩
  
  intro U W f
  ext x
  by_cases hW : genericPoint X ∈ W.unop
  · have hU : genericPoint X ∈ U.unop := f.unop.le hW
    let V := mo68787Stalk X F
    let f' : mo68787Point X ⁻¹ᵁ W.unop ⟶ mo68787Point X ⁻¹ᵁ U.unop :=
      homOfLE (fun _ hz => f.unop.le hz)
    change mo68787App X F W.unop (F.presheaf.map f x) =
      (tilde V).presheaf.map f'.op (mo68787App X F U.unop x)
    let z : V := F.presheaf.germ U.unop (genericPoint X) hU x
    have e₁ := mo68787_app_apply X F hW (F.presheaf.map f x)
    have e₂ := congrArg (fun y : V => tilde.toOpen V (mo68787Point X ⁻¹ᵁ W.unop) y)
      (TopCat.Presheaf.germ_res_apply F.presheaf f.unop _ hW x)
    have e₃ : (tilde V).presheaf.map f'.op (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U.unop) z) =
        tilde.toOpen V (mo68787Point X ⁻¹ᵁ W.unop) z :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_res V _ _ f')) z
    have e₄ := congrArg (fun y => (tilde V).presheaf.map f'.op y) (mo68787_app_apply X F hU x)
    exact e₁.trans (e₂.trans (e₃.symm.trans e₄.symm))
  · change _ = (_ : Γ((mo68787T X).obj (mo68787Stalk X F), W.unop))
    have : Subsingleton Γ((tilde (mo68787Stalk X F)), mo68787Point X ⁻¹ᵁ W.unop) := by
      rw [mo68787_preimage_bot hW]
      exact mo68787_bot_subsingleton _
    apply @Subsingleton.elim
      (↑Γ((tilde (mo68787Stalk X F)), mo68787Point X ⁻¹ᵁ W.unop)) this




theorem mo68787_localQuasicoherent (X : Scheme.{u}) [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) (hx : genericPoint X ∈ U) (M : (Spec X.functionField).Modules)
    [SheafOfModules.IsQuasicoherent.{u} M] :
    SheafOfModules.IsQuasicoherent.{u} (((mo68787Push X).obj M).restrict hU.fromSpec) := by
  let f := Spec.map (X.presheaf.germ U (genericPoint X) hx)
  let i := hU.fromSpec
  let S := (Scheme.Modules.pushforward f).obj M
  have : IsIso M.fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  have hS : SheafOfModules.IsQuasicoherent.{u} S :=
    (isQuasicoherent_iff_isIso_fromTildeΓ S).mpr
      (isIso_fromTildeΓ_pushforward (X.presheaf.germ U (genericPoint X) hx) M)
  let e : (Scheme.Modules.pushforward i).obj S ≅ (mo68787Push X).obj M :=
    (Scheme.Modules.pushforwardComp f i).app M ≪≫
      (Scheme.Modules.pushforwardCongr (hU.fromSpecStalk_eq_fromSpecStalk hx)).app M
  let e' : S ≅ ((mo68787Push X).obj M).restrict i :=
    (asIso ((Scheme.Modules.restrictAdjunction i).counit.app S)).symm ≪≫
      (Scheme.Modules.restrictFunctor i).mapIso e
  exact (SheafOfModules.isQuasicoherent.{u} _).prop_of_iso e' hS


theorem mo68787_globalQuasicoherent (X : Scheme.{u}) [IsIntegral X]
    (M : (Spec X.functionField).Modules) [SheafOfModules.IsQuasicoherent.{u} M] :
    SheafOfModules.IsQuasicoherent.{u} ((mo68787Push X).obj M) := by
  classical
  let G := (mo68787Push X).obj M
  let I := {U : X.Opens // IsAffineOpen U ∧ U ≠ ⊥}
  refine SheafOfModules.QuasicoherentData.isQuasicoherent.{u,u,u,u}
    (SheafOfModules.QuasicoherentData.mk.{u,u} I (M := G) Subtype.val
      ((Opens.coversTop_iff X _).mpr ?_) (fun U => ?_))
  · rw [TopologicalSpace.IsOpenCover]
    apply top_unique
    intro x _
    obtain ⟨U, hU, hx, _⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (X.isBasis_affineOpens)) (show x ∈ (⊤ : X.Opens) from trivial)
    let j : I := ⟨U, hU, fun h => by subst U; exact hx⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hx⟩
  · let U₀ : X.Opens := U.val
    let hU : IsAffineOpen U₀ := U.property.1
    have hg : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
      IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ X) isClosed_univ
    have hx : genericPoint X ∈ U₀ := (hg.mem_open_set_iff U₀.isOpen).mpr (by
      rw [Set.univ_inter]
      exact Set.nonempty_iff_ne_empty.mpr (fun e => U.property.2 (SetLike.coe_injective e)))
    let A := G.restrict hU.fromSpec
    have hA : SheafOfModules.IsQuasicoherent.{u} A := mo68787_localQuasicoherent X hU hx M
    have hIsoA : IsIso A.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ A).mp hA
    let N := (modulesSpecToSheaf.obj A).presheaf.obj (op ⊤)
    let P : SheafOfModules.Presentation A := @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ A.fromTildeΓ hIsoA
      (presentationTilde N Set.univ (by simp) _ (Submodule.span_eq _))
    let g := hU.isoSpec.hom
    let E := Scheme.Modules.overEquiv U₀
    let e : (Scheme.Modules.restrictFunctor g).obj A ≅ G.restrict U₀.ι :=
      (Scheme.Modules.restrictFunctorComp g hU.fromSpec).symm.app G ≪≫
        (Scheme.Modules.restrictFunctorCongr (f := g ≫ hU.fromSpec) (g := U₀.ι)
          (by
            change hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U₀.ι = U₀.ι
            exact hU.isoSpec.hom_inv_id_assoc _)).app G
    have hIsoE : IsIso e.hom := e.isIso_hom
    have hCol : PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor g) :=
      (Scheme.Modules.restrictAdjunction g).leftAdjoint_preservesColimits
    let P' : SheafOfModules.Presentation (G.restrict U₀.ι) :=
      @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom hIsoE
        (@SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P
          (Scheme.Modules.restrictFunctor g) hCol (Scheme.Modules.restrictUnitIso g).symm)
    let unitOver := SheafOfModules.unit (Sheaf.over X.ringCatSheaf U₀)
    let eu : E.functor.obj unitOver ≅ SheafOfModules.unit (↑U₀ : Scheme).ringCatSheaf :=
      (Scheme.Modules.overFunctorEquiv U₀).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
        Scheme.Modules.restrictUnitIso U₀.ι
    let eu' := E.unitIso.app unitOver ≪≫ E.inverse.mapIso eu
    let eG : E.inverse.obj (G.restrict U₀.ι) ≅ G.over U₀ :=
      E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U₀).app G).symm ≪≫
        (E.unitIso.app (G.over U₀)).symm
    have hCol' : PreservesColimitsOfSize.{u,u} E.inverse := E.symm.toAdjunction.leftAdjoint_preservesColimits
    have hIsoG : IsIso eG.hom := eG.isIso_hom
    exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eG.hom hIsoG
      (@SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P' E.inverse hCol' eu')


theorem mo68787_affineGerm {R : CommRingCat.{u}} [IsDomain R]
    (M : (Spec R).Modules) [SheafOfModules.IsQuasicoherent.{u} M]
    [Module.IsTorsionFree R (Γ(M, (⊤ : (Spec R).Opens)))]
    (x : Spec R) : Function.Injective (M.presheaf.germ ⊤ x trivial) := by
  intro s t h
  obtain ⟨W, hxW, f, g, hfg⟩ := M.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial s t h
  have he : f = g := Subsingleton.elim _ _
  rw [← he] at hfg
  obtain ⟨_, ⟨r, rfl⟩, hxr, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxW W.isOpen
  let i : PrimeSpectrum.basicOpen r ⟶ W := homOfLE hle
  have heq : M.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op s =
      M.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op t := by
    have e : (homOfLE (show PrimeSpectrum.basicOpen r ≤ (⊤ : (Spec R).Opens) from le_top)).op = f.op ≫ i.op := Subsingleton.elim _ _
    have em := (congrArg (fun z => M.presheaf.map z) e).trans
      (M.presheaf.map_comp f.op i.op)
    exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom em) s).trans
      ((congrArg (fun z => M.presheaf.map i.op z) hfg).trans
        (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom em) t).symm)
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing M).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M) r
  let l := (modulesSpecToSheaf.obj M).obj.map (PrimeSpectrum.basicOpen r).leTop.op
  have : IsLocalizedModule (Submonoid.powers r) l.hom := hloc
  have hi := (IsLocalizedModule.injective_iff_isRegular (Submonoid.powers r) l.hom).mpr ?_
  · exact hi heq
  · intro c
    have hr : r ≠ 0 := fun h0 => hxr (h0 ▸ x.asIdeal.zero_mem)
    obtain ⟨n, hn⟩ := c.property
    have hc : (c : R) ≠ 0 := hn ▸ pow_ne_zero n hr
    change Function.Injective (fun m : Γ(M, (⊤ : (Spec R).Opens)) => (c : R) • m)
    exact smul_right_injective (↑Γ(M, (⊤ : (Spec R).Opens))) hc

theorem mo68787_germOnAffine {X : Scheme.{u}} [IsIntegral X] (F : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} F] (hF : OMA.S_mo_68787.torsionFree F)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Function.Injective (F.presheaf.germ U x hx) := by
  let i := hU.fromSpec
  have hr : i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens) = U := by
    ext z
    change z ∈ i '' (Set.univ : Set (Spec Γ(X,U))) ↔ z ∈ U
    rw [Set.image_univ, hU.range_fromSpec]
    rfl
  obtain ⟨y, hy⟩ : x ∈ Set.range i := hU.range_fromSpec.symm ▸ hx
  let M := (Scheme.Modules.restrictFunctor i).obj F
  have hQ : SheafOfModules.IsQuasicoherent.{u} M :=
    Scheme.Modules.isQuasicoherent_restrictFunctor i F
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have hD : IsDomain Γ(X, U) := inferInstance
  let e := Scheme.Modules.restrictAppIso i F ⊤
  have htF : Module.IsTorsionFree Γ(X, i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens))
      Γ(F, i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens)) :=
    hF _ (by rw [hr]; intro hu; rw [hu] at hx; exact hx)
  have hD' : IsDomain Γ(X, i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens)) := by
    rw [hr]
    exact hD
  have htM : Module.IsTorsionFree Γ(X,U) (Γ(M, (⊤ : (Spec Γ(X,U)).Opens))) := by
    constructor
    intro r hReg s t hst
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    let j := (Scheme.ΓSpecIso Γ(X, U)).inv
    let k := (Scheme.Hom.appIso i ⊤).inv
    have hne : (k (j r)) ≠ 0 := by
      intro hz
      apply hReg.ne_zero
      apply (ConcreteCategory.bijective_of_isIso j).injective
      apply (ConcreteCategory.bijective_of_isIso k).injective
      exact hz.trans ((show k (j 0) = 0 by simp [k, j])).symm
    have hlin (z : Γ(M, (⊤ : (Spec Γ(X,U)).Opens))) :
        e.hom (r • z) = k (j r) • e.hom z :=
      Scheme.Modules.smul_restrictAppIso_hom_apply i F ⊤ (j r) z
    apply smul_right_injective (↑Γ(F, i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens))) hne
    exact (hlin s).symm.trans ((congrArg (fun z => e.hom z) hst).trans (hlin t))
  subst x
  have hinj := mo68787_affineGerm M y
  let eS := (Scheme.Modules.restrictStalkNatIso i y).hom.app F
  let g := ((Scheme.Modules.restrictFunctor i).obj F).presheaf.germ ⊤ y trivial
  have heS : IsIso eS := ((Scheme.Modules.restrictStalkNatIso i y).app F).isIso_hom
  have hg : Function.Injective (g ≫ eS) := by
    intro a b hab
    apply hinj
    apply (ConcreteCategory.bijective_of_isIso eS).injective
    exact (ConcreteCategory.comp_apply g eS a).symm.trans
      (hab.trans (ConcreteCategory.comp_apply g eS b))
  have hh := Scheme.Modules.germ_restrictStalkNatIso_hom_app (U := ⊤) i y F trivial
  have hp := congrArg (fun f => Function.Injective (AddCommGrpCat.Hom.hom f)) hh
  have hinj' := Eq.mp hp hg
  have H (W : X.Opens) (hw : W = i ''ᵁ (⊤ : (Spec Γ(X,U)).Opens))
      (hyW : i y ∈ W) : Function.Injective (F.presheaf.germ W (i y) hyW) := by
    subst W
    exact hinj'
  exact H U hr.symm hx

theorem mo68787_genericGermInjective (X : Scheme.{u}) [IsIntegral X] (F : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} F] (hF : OMA.S_mo_68787.torsionFree F)
    {U : X.Opens} (hU : genericPoint X ∈ U) :
    Function.Injective (F.presheaf.germ U (genericPoint X) hU) := by
  intro s t hst
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨W, hW, hxW, hWU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  have hWg : genericPoint X ∈ W := mo68787_generic_mem (by
    intro he
    rw [he] at hxW
    exact hxW)
  refine ⟨W, hWU, hxW, mo68787_germOnAffine F hF hW hWg ?_⟩
  exact (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hWU) _ hWg s).trans
    (hst.trans (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hWU) _ hWg t).symm)

theorem mo68787_mapMono (X : Scheme.{u}) [IsIntegral X] (F : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} F] (hF : OMA.S_mo_68787.torsionFree F) :
    Mono (mo68787Map X F) := by
  constructor
  intro Z g h he
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  by_cases hg : genericPoint X ∈ U
  · have eq := congrArg (fun z : Z ⟶ (mo68787T X).obj (mo68787Stalk X F) =>
      z.app U x) he
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at eq
    have eq' : mo68787App X F U (g.app U x) = mo68787App X F U (h.app U x) := eq
    have h' := (mo68787_app_apply X F hg (g.app U x)).symm.trans
      (eq'.trans (mo68787_app_apply X F hg (h.app U x)))
    exact mo68787_genericGermInjective X F hF hg
      ((mo68787_toOpen_bijective X _ hg).injective h')
  · have hU : U = ⊥ := by
      by_contra ht
      exact hg (mo68787_generic_mem ht)
    subst U
    exact (mo68787_bot_subsingleton F).elim _ _

theorem mo68787_toOpen_restrict (X : Scheme.{u}) [IsIntegral X]
    (V : ModuleCat.{u} X.functionField) {U W : X.Opens} (f : W ⟶ U) (v : V) :
    ((mo68787T X).obj V).presheaf.map f.op (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U) v) =
      tilde.toOpen V (mo68787Point X ⁻¹ᵁ W) v := by
  let f' : mo68787Point X ⁻¹ᵁ W ⟶ mo68787Point X ⁻¹ᵁ U :=
    homOfLE (fun _ hz => f.le hz)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_res V _ _ f')) v

theorem mo68787_mapDetect (X : Scheme.{u}) [IsIntegral X] (F : X.Modules)
    {p q : (mo68787T X).obj (mo68787Stalk X F) ⟶ (mo68787T X).obj (mo68787Stalk X F)}
    (h : mo68787Map X F ≫ p = mo68787Map X F ≫ q) : p = q := by
  let V := mo68787Stalk X F
  let G := (mo68787T X).obj V
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change p.app U x = q.app U x
  by_cases hU : genericPoint X ∈ U
  · obtain ⟨v, rfl⟩ := (mo68787_toOpen_bijective X V hU).surjective x
    obtain ⟨W, hW, y, hy⟩ := F.presheaf.exists_germ_eq (x := genericPoint X) v
    let B := U ⊓ W
    have hB : genericPoint X ∈ B := ⟨hU, hW⟩
    let i : B ⟶ U := homOfLE inf_le_left
    let j : B ⟶ W := homOfLE inf_le_right
    have hi : Function.Injective (G.presheaf.map i.op) := by
      intro a b hab
      obtain ⟨c, rfl⟩ := (mo68787_toOpen_bijective X V hU).surjective a
      obtain ⟨d, rfl⟩ := (mo68787_toOpen_bijective X V hU).surjective b
      have hh := (mo68787_toOpen_restrict X V i c).symm.trans
        (hab.trans (mo68787_toOpen_restrict X V i d))
      rw [(mo68787_toOpen_bijective X V hB).injective hh]
    have eq := congrArg (fun z : F ⟶ G => z.app W y) h
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at eq
    have hy' : mo68787App X F W y = tilde.toOpen V (mo68787Point X ⁻¹ᵁ W) v :=
      (mo68787_app_apply X F hW y).trans
        (congrArg (fun z : V => tilde.toOpen V (mo68787Point X ⁻¹ᵁ W) z) hy)
    have hW' : p.app W (tilde.toOpen V (mo68787Point X ⁻¹ᵁ W) v) =
        q.app W (tilde.toOpen V (mo68787Point X ⁻¹ᵁ W) v) :=
      (congrArg (fun z => p.app W z) hy').symm.trans
        (eq.trans (congrArg (fun z => q.app W z) hy'))
    have res (s : G ⟶ G) {D : X.Opens} (k : B ⟶ D) :
        G.presheaf.map k.op (s.app D (tilde.toOpen V (mo68787Point X ⁻¹ᵁ D) v)) =
          s.app B (tilde.toOpen V (mo68787Point X ⁻¹ᵁ B) v) := by
      have hk := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (s.mapPresheaf.naturality k.op)) (tilde.toOpen V (mo68787Point X ⁻¹ᵁ D) v)
      exact hk.symm.trans (congrArg (fun z => s.app B z) (mo68787_toOpen_restrict X V k v))
    apply hi
    exact (res p i).trans ((res p j).symm.trans
      ((congrArg (fun z => G.presheaf.map j.op z) hW').trans ((res q j).trans (res q i).symm)))
  · have hs : Subsingleton Γ((tilde V), mo68787Point X ⁻¹ᵁ U) := by
      rw [mo68787_preimage_bot hU]
      exact mo68787_bot_subsingleton _
    exact @Subsingleton.elim _ hs _ _

noncomputable def mo68787EvalIso (X : Scheme.{u}) [IsIntegral X] (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    forget₂ (ModuleCat.{u} X.functionField) Ab ≅
      mo68787T X ⋙ Scheme.Modules.toPresheafOfModules X ⋙
        PresheafOfModules.evaluation X.ringCatSheaf.obj (op U) ⋙
          forget₂ (ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj (op U))) Ab := by
  let A := forget₂ (ModuleCat.{u} X.functionField) Ab
  have inst (V : ModuleCat.{u} X.functionField) :
      IsIso (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U)) := by
    rw [mo68787_preimage_top hU]
    infer_instance
  let e (V : ModuleCat.{u} X.functionField) := asIso (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U))
  refine NatIso.ofComponents (fun V => ?_) ?_
  · let eAb := A.mapIso (e V)
    exact eAb
  intro V W f
  change A.map f ≫ A.map (tilde.toOpen W (mo68787Point X ⁻¹ᵁ U)) =
    A.map (tilde.toOpen V (mo68787Point X ⁻¹ᵁ U)) ≫
      A.map ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op (mo68787Point X ⁻¹ᵁ U)))
  exact (A.map_comp _ _).symm.trans
    ((congrArg (fun z => A.map z) (tilde.toOpen_map_app f (mo68787Point X ⁻¹ᵁ U)).symm).trans
      (A.map_comp _ _))

theorem mo68787_preservesColimit (X : Scheme.{u}) [IsIntegral X]
    {J : Type u} [Category.{u} J] (D : J ⥤ ModuleCat.{u} X.functionField) :
    PreservesColimit D (mo68787T X) := by
  constructor
  intro c hc
  refine ⟨?_⟩
  let P := Scheme.Modules.toPresheafOfModules X
  have : ReflectsColimitsOfSize.{u,u} P := fullyFaithful_reflectsColimits P
  apply isColimitOfReflects P
  apply PresheafOfModules.evaluationJointlyReflectsColimits
  intro U
  let E := mo68787T X ⋙ P ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj U
  change IsColimit (E.mapCocone c)
  by_cases h : genericPoint X ∈ U.unop
  · let Q := forget₂ (ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj U)) Ab
    have hpres : PreservesColimit D (E ⋙ Q) := by
      exact preservesColimit_of_natIso D (mo68787EvalIso X U.unop h)
    have : ReflectsColimit (D ⋙ E) Q :=
      reflectsColimit_of_reflectsIsomorphisms (D ⋙ E) Q
    apply isColimitOfReflects Q
    exact isColimitOfPreserves (E ⋙ Q) hc
  · have hzero (V : ModuleCat.{u} X.functionField) : IsZero (E.obj V) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      change Subsingleton (Γ(tilde V, mo68787Point X ⁻¹ᵁ U.unop))
      rw [mo68787_preimage_bot h]
      exact mo68787_bot_subsingleton _
    refine IsColimit.ofIsZero _ ((Functor.isZero_iff _).mpr ?_) (hzero c.pt)
    exact fun j => hzero (D.obj j)

theorem mo68787_coproduct (X : Scheme.{u}) [IsIntegral X]
    (V : ModuleCat.{u} X.functionField) :
    ∃ I : Type u, Nonempty ((mo68787T X).obj V ≅
      ∐ fun _ : I => OMA.S_mo_68787.rationalFunctions X) := by
  classical
  let K := X.functionField
  let b := Module.Basis.ofVectorSpace K V
  let I := Module.Basis.ofVectorSpaceIndex K V
  let A : I → ModuleCat.{u} K := fun _ => ModuleCat.of K K
  let d : (I →₀ K) ≃ₗ[K] DirectSum I (fun _ => K) :=
    { finsuppEquivDFinsupp with
      map_add' := by intro x y; ext i; rfl
      map_smul' := by intro c x; ext i; rfl }
  let e : V ≅ ∐ A :=
    b.repr.toModuleIso ≪≫ d.toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum A).symm
  have : PreservesColimit (Discrete.functor A) (mo68787T X) := mo68787_preservesColimit X _
  refine ⟨I, ⟨(mo68787T X).mapIso e ≪≫ PreservesCoproduct.iso _ A ≪≫ Sigma.mapIso (fun _ => ?_)⟩⟩
  exact (mo68787Push X).mapIso tildeSelf

open OMA.S_mo_68787

theorem mo68787_iso_of_injective {C : Type*} [Category C] {F G : C}
    [Injective F] (a : F ⟶ G) [Mono a]
    (h : ∀ (p q : G ⟶ G), a ≫ p = a ≫ q → p = q) :
    Nonempty (F ≅ G) := by
  let r := Injective.factorThru (𝟙 F) a
  have hr : a ≫ r = 𝟙 F := Injective.comp_factorThru (𝟙 F) a
  refine ⟨⟨a, r, hr, h _ _ ?_⟩⟩
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

theorem mo68787_conclusion (X : Scheme.{u}) [IsIntegral X] (F : (quasiCoherent X).FullSubcategory)
    (hF : torsionFree F.obj) (hI : Injective F) :
    ∃ I : Type u, Nonempty (F.obj ≅ ∐ fun _ : I => rationalFunctions X) := by
  let Q := quasiCoherent X
  have hQ : SheafOfModules.IsQuasicoherent.{u} F.obj := F.property
  let V := mo68787Stalk X F.obj
  let G := (mo68787T X).obj V
  have hG : quasiCoherent X G := mo68787_globalQuasicoherent X (tilde V)
  let G' : Q.FullSubcategory := ⟨G, hG⟩
  let a : F ⟶ G' := Q.fullyFaithfulι.preimage (mo68787Map X F.obj)
  have ha : Q.ι.map a = mo68787Map X F.obj := Q.fullyFaithfulι.map_preimage _
  have : Mono (Q.ι.map a) := ha ▸ mo68787_mapMono X F.obj hF
  have : Mono a := Functor.mono_of_mono_map Q.ι ‹Mono (Q.ι.map a)›
  obtain ⟨e⟩ := mo68787_iso_of_injective a (by
    intro p q hpq
    apply Q.ι.map_injective
    apply mo68787_mapDetect X F.obj
    calc
      _ = Q.ι.map (a ≫ p) := by rw [Functor.map_comp, ha]
      _ = Q.ι.map (a ≫ q) := congrArg (fun z => Q.ι.map z) hpq
      _ = _ := by rw [Functor.map_comp, ha])
  obtain ⟨I, ⟨i⟩⟩ := mo68787_coproduct X V
  exact ⟨I, ⟨Q.ι.mapIso e ≪≫ i⟩⟩

theorem OMA.solution : @OMA.S_mo_68787.claim := by
  exact mo68787_conclusion
