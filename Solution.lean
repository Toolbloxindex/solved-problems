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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_369542
open scoped TensorProduct
universe u

namespace Mo369542


set_option maxHeartbeats 1000000 in
noncomputable def tensor_projection {B S : Type u} [CommRing B] [CommRing S]
    (j : B →+* S) (M : ModuleCat.{u} S) :
    (ModuleCat.extendScalars j ⋙ MonoidalCategory.tensorLeft M) ⋙ ModuleCat.restrictScalars j ≅
      MonoidalCategory.tensorLeft ((ModuleCat.restrictScalars j).obj M) := by
  letI : Algebra B S := j.toAlgebra
  let M' := (ModuleCat.restrictScalars j).obj M
  letI : Module B M := M'.isModule
  letI : IsScalarTower B S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : SMulCommClass S B M := ⟨fun s b m => by
    change s • j b • m = j b • s • m
    exact smul_comm s (j b) m⟩
  letI : SMulCommClass B S M := ⟨fun b s m => (smul_comm s b m).symm⟩
  let e (N : ModuleCat.{u} B) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B S S M N).restrictScalars B
  refine NatIso.ofComponents (fun N => (e N).toModuleIso) ?_
  intro N K h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  let l : (S ⊗[B] N) →ₗ[S] (S ⊗[B] K) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id h.hom
  let l' : (M ⊗[S] (S ⊗[B] N)) →ₗ[S] (M ⊗[S] (S ⊗[B] K)) :=
    TensorProduct.map LinearMap.id l
  let r : (M ⊗[B] N) →ₗ[B] (M ⊗[B] K) :=
    TensorProduct.map LinearMap.id h.hom
  change M ⊗[S] (S ⊗[B] N) at t
  change e K (l' t) = r (e N t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s n =>
      simp only [l', l, r, e, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        TensorProduct.AlgebraTensorModule.map_tmul, LinearEquiv.restrictScalars_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

set_option maxHeartbeats 1200000 in
lemma tor_relative {B S : Type u} [CommRing B] [CommRing S]
    (j : B →+* S) (hj : j.Flat) (M : ModuleCat.{u} S) (N : ModuleCat.{u} B)
    (hM : Module.Flat B ((ModuleCat.restrictScalars j).obj M))
    (n : ℕ) :
    IsZero (((Tor (ModuleCat S) (n+1)).obj M).obj ((ModuleCat.extendScalars j).obj N)) := by
  let L : ModuleCat B ⥤ ModuleCat S := ModuleCat.extendScalars j
  let T : ModuleCat S ⥤ ModuleCat S := MonoidalCategory.tensorLeft M
  let R : ModuleCat S ⥤ ModuleCat B := ModuleCat.restrictScalars j
  let T' : ModuleCat B ⥤ ModuleCat B := MonoidalCategory.tensorLeft (R.obj M)
  letI : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hj
  letI : L.PreservesProjectiveObjects := ⟨fun {P} hP =>
    (ModuleCat.extendRestrictScalarsAdj j).map_projective P hP⟩
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  let P := projectiveResolution N
  let Q := L.mapProjectiveResolution P
  apply IsZero.of_iso _ (Q.isoLeftDerivedObj T (n+1))
  apply HomologicalComplex.ExactAt.isZero_homology
  let D := P.complex.sc (n+1)
  have hD : D.Exact := P.complex_exactAt_succ n
  letI : PreservesFiniteLimits T' := (Module.Flat.iff_preservesFiniteLimits_tensorLeft (R.obj M)).mp hM
  have he : (D.map T').Exact := hD.map T'
  have e : D.map ((L ⋙ T) ⋙ R) ≅ D.map T' := by
    exact D.mapNatIso (tensor_projection j M)
  have he' : (D.map ((L ⋙ T) ⋙ R)).Exact := (ShortComplex.exact_iff_of_iso e).mpr he
  rw [HomologicalComplex.exactAt_iff]
  change (D.map (L ⋙ T)).Exact
  apply ModuleCat.shortComplex_exact
  have h : Function.Exact ⇑(ConcreteCategory.hom (D.map ((L ⋙ T) ⋙ R)).f)
      ⇑(ConcreteCategory.hom (D.map ((L ⋙ T) ⋙ R)).g) := by
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he'
  exact h

set_option maxHeartbeats 1000000 in
lemma tensor_incl_flat (k A B : Type u) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] :
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom.Flat := by
  let T := A ⊗[k] B
  let j := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  letI : Algebra B T := j.toAlgebra
  change Module.Flat B T
  let e := TensorProduct.comm k A B
  have eB : T ≃ₗ[B] B ⊗[k] A := by
    refine { e.toAddEquiv with map_smul' := ?_ }
    intro b t
    change e (b • t) = b • e t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a b' =>
      change e (((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] b')) = b • e (a ⊗ₜ[k] b')
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      dsimp [e]
      rw [TensorProduct.smul_tmul']
      rfl
  letI : Module.Free k A := Module.Free.of_divisionRing k A
  letI : Module.Flat B (B ⊗[k] A) := Module.Flat.baseChange k B A
  exact Module.Flat.of_linearEquiv eB

set_option maxHeartbeats 1500000 in
lemma tensor_incl_module_flat (k A B : Type u) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (M : ModuleCat.{u} A) :
    let i := (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom
    let j := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
    Module.Flat B ((ModuleCat.restrictScalars j).obj ((ModuleCat.extendScalars i).obj M)) := by
  dsimp only
  let T := A ⊗[k] B
  let i := (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom
  let j := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  letI : Algebra B T := j.toAlgebra
  letI : Module k M := Module.compHom M (algebraMap k A)
  letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change Module.Flat B ((ModuleCat.restrictScalars j).obj ((ModuleCat.extendScalars i).obj M))
  let N := (ModuleCat.restrictScalars j).obj ((ModuleCat.extendScalars i).obj M)
  let C := (ModuleCat.restrictScalars i).obj (ModuleCat.of T T)
  let c : C ≃ₗ[A] T := by
    refine { AddEquiv.refl C with map_smul' := ?_ }
    intro a t
    change T at t
    change i a * t = a • t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, smul_add, hx, hy]
    | tmul a' b =>
      change ((a ⊗ₜ[k] (1 : B)) * (a' ⊗ₜ[k] b)) = a • (a' ⊗ₜ[k] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul']
      rfl
  let f := ((TensorProduct.congr c (LinearEquiv.refl A M)).trans (TensorProduct.comm A T M)).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k A A M B)
  let e : (C ⊗[A] M) ≃+ (B ⊗[k] M) := f.toAddEquiv.trans (TensorProduct.comm k M B).toAddEquiv
  have eB : N ≃ₗ[B] B ⊗[k] M := by
    refine { e with map_smul' := ?_ }
    intro b v
    letI : Module B (C ⊗[A] M) := N.isModule
    change C ⊗[A] M at v
    change e (b • v) = b • e v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul t m =>
      change T at t
      induction t using TensorProduct.induction_on with
      | zero =>
        have hz : (show C from (0 : T)) ⊗ₜ[A] m = 0 := TensorProduct.zero_tmul _ _
        simp only [hz, smul_zero, map_zero]
      | add x y hx hy =>
        have ha : (show C from (x + y : T)) ⊗ₜ[A] m =
          (show C from x) ⊗ₜ[A] m + (show C from y) ⊗ₜ[A] m :=
          TensorProduct.add_tmul _ _ _
        simp only [ha, smul_add, map_add, hx, hy]
      | tmul a b' =>
        change e ((((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] b')) ⊗ₜ[A] m) =
          b • e ((a ⊗ₜ[k] b') ⊗ₜ[A] m)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have he (a : A) (b' : B) (m : M) :
            e ((a ⊗ₜ[k] b') ⊗ₜ[A] m) = b' ⊗ₜ[k] (a • m) := by
          change TensorProduct.comm k M B
            ((TensorProduct.AlgebraTensorModule.cancelBaseChange k A A M B)
              ((TensorProduct.comm A T M) ((TensorProduct.congr c (LinearEquiv.refl A M))
                ((a ⊗ₜ[k] b') ⊗ₜ[A] m)))) = _
          change TensorProduct.comm k M B
            ((TensorProduct.AlgebraTensorModule.cancelBaseChange k A A M B)
              ((TensorProduct.comm A T M) ((a ⊗ₜ[k] b') ⊗ₜ[A] m))) = _
          rw [TensorProduct.comm_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            TensorProduct.comm_tmul]
        rw [he, he, TensorProduct.smul_tmul']
        rfl
  letI : Module.Free k M := Module.Free.of_divisionRing k M
  letI : Module.Flat B (B ⊗[k] M) := Module.Flat.baseChange k B M
  exact Module.Flat.of_linearEquiv eB

set_option maxHeartbeats 1000000 in
lemma tor_flat_baseChange {A S : Type u} [CommRing A] [CommRing S]
    (l : A →+* S) (hl : l.Flat) (M N : ModuleCat.{u} A) (n : ℕ)
    (h : IsZero (((Tor (ModuleCat A) n).obj M).obj N)) :
    IsZero (((Tor (ModuleCat S) n).obj ((ModuleCat.extendScalars l).obj M)).obj
      ((ModuleCat.extendScalars l).obj N)) := by
  let L : ModuleCat A ⥤ ModuleCat S := ModuleCat.extendScalars l
  let U : ModuleCat A ⥤ ModuleCat A := MonoidalCategory.tensorLeft M
  let V : ModuleCat S ⥤ ModuleCat S := MonoidalCategory.tensorLeft (L.obj M)
  letI : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hl
  letI : L.PreservesProjectiveObjects := ⟨fun {P} hP =>
    (ModuleCat.extendRestrictScalarsAdj l).map_projective P hP⟩
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  let P := projectiveResolution N
  let Q := L.mapProjectiveResolution P
  have e : L ⋙ V ≅ U ⋙ L := by
    refine NatIso.ofComponents (fun W => Functor.Monoidal.μIso (ModuleCat.extendScalars l) M W) ?_
    intro W W' a
    simpa [U, V, L, MonoidalCategory.tensorLeft] using
      Functor.LaxMonoidal.μ_natural (ModuleCat.extendScalars l) (𝟙 M) a
  apply IsZero.of_iso _ (Q.isoLeftDerivedObj V n)
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff]
  let D := P.complex.sc n
  change (D.map (L ⋙ V)).Exact
  apply (ShortComplex.exact_iff_of_iso (D.mapNatIso e)).mpr
  change ((D.map U).map L).Exact
  apply ShortComplex.Exact.map
  change ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).ExactAt n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact h.of_iso (P.isoLeftDerivedObj U n).symm

set_option maxHeartbeats 600000 in
noncomputable def affine_pushforward_module {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let L := (Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor).obj M
    let N := (moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom).obj M
    have e : L ≃ₗ[R] N := by
      refine { AddEquiv.refl L with map_smul' := ?_ }
      intro r m
      have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) r
      let m' : Γ(M, ⊤) := m
      change ((Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) • m' =
        (Scheme.ΓSpecIso S).inv.hom (f.hom r) • m'
      exact congrArg (fun s : Γ(Spec S, ⊤) => s • m') h.symm
    exact e.toModuleIso
  · intro M N g
    rfl

noncomputable def affine_pullback_tilde {R S : CommRingCat.{u}} (f : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  (tilde.adjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction).ofNatIsoRight
    (affine_pushforward_module f).symm)

lemma stalk_germ_smul {X : Scheme.{u}} (M : X.Modules) (x : X) (U : X.Opens)
    (hx : x ∈ U) (r : Γ(X, U)) (m : Γ(M, U)) :
    (M.presheaf.germ U x hx).hom (r • m) =
      (X.presheaf.germ U x hx).hom r • (show moduleStalk M x from (M.presheaf.germ U x hx).hom m) := by
  let S := TopCat.Presheaf.stalk X.ringCatSheaf.obj x
  letI : Module S (M.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier M.val x
  let smul' (s : S) (m : M.presheaf.stalk x) := s • m
  let diagram := (TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf
  let comparison := preservesColimitIso (forget₂ CommRingCat RingCat) diagram
  have hc := ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom (forget₂ CommRingCat RingCat) diagram (op ⟨U, hx⟩)) r
  change comparison.hom.hom ((X.presheaf.germ U x hx).hom r) =
    (TopCat.Presheaf.germ X.ringCatSheaf.obj U x hx).hom r at hc
  change (M.presheaf.germ U x hx).hom (r • m) =
    smul' (comparison.hom.hom ((X.presheaf.germ U x hx).hom r)) ((M.presheaf.germ U x hx).hom m)
  rw [hc]
  exact PresheafOfModules.germ_ringCat_smul M.val x U hx r m

lemma stalk_pair_induction {X : Scheme.{u}} (M : X.Modules) (x : X)
    (P : X.presheaf.stalk x → moduleStalk M x → Prop)
    (h : ∀ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) (m : Γ(M, U)),
      P ((X.presheaf.germ U x hx).hom r) ((M.presheaf.germ U x hx).hom m))
    (r : X.presheaf.stalk x) (m : moduleStalk M x) : P r m := by
  obtain ⟨U, hU, r, hr⟩ := X.presheaf.germ_exist (x := x) r
  obtain ⟨V, hV, m, hm⟩ := M.presheaf.germ_exist (x := x) m
  let W := U ⊓ V
  have hw : x ∈ W := ⟨hU, hV⟩
  let a : W ⟶ U := homOfLE inf_le_left
  let b : W ⟶ V := homOfLE inf_le_right
  have H := h W hw ((X.presheaf.map a.op).hom r) ((M.presheaf.map b.op).hom m)
  rw [X.presheaf.germ_res_apply a x hw, M.presheaf.germ_res_apply b x hw] at H
  exact hr ▸ hm ▸ H

set_option maxHeartbeats 1000000 in
noncomputable def stalk_iso {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (x : X) : moduleStalk M x ≅ moduleStalk N x := by
  let t := (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e
  let a : moduleStalk M x ≃+ moduleStalk N x :=
    AddEquiv.ofBijective t.hom.hom (ConcreteCategory.bijective_of_isIso t.hom)
  let L := moduleStalk M x
  let R := moduleStalk N x
  let e' : L ≃ₗ[X.presheaf.stalk x] R := by
    refine { a with map_smul' := ?_ }
    apply stalk_pair_induction M x
    intro U hx r m
    have h (m : Γ(M, U)) :
        a ((M.presheaf.germ U x hx).hom m) =
          (N.presheaf.germ U x hx).hom ((e.hom.app U).hom m) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx e.hom.mapPresheaf m
    change a ((X.presheaf.germ U x hx).hom r • (show L from (M.presheaf.germ U x hx).hom m)) =
      (X.presheaf.germ U x hx).hom r • a ((M.presheaf.germ U x hx).hom m)
    rw [← stalk_germ_smul M, h, h, ← stalk_germ_smul N]
    congr 1
    exact e.hom.app_smul r m
  exact e'.toModuleIso

set_option maxHeartbeats 1000000 in
noncomputable def tilde_stalk_iso {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (x : Spec R) :
    (ModuleCat.extendScalars (StructureSheaf.toStalk R x).hom).obj M ≅
      moduleStalk (tilde M) x := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let S := (Spec R).presheaf.stalk x
  letI : Algebra R S := (StructureSheaf.toStalk R x).hom.toAlgebra
  let N := moduleStalk (tilde M) x
  let St := (tilde M).presheaf.stalk x
  letI : Module S St :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier (tilde M).val x
  let T := ModuleCat.of S St
  letI : Module R St := tilde.instModuleCarrierCarrierStalkAbPresheaf M x
  letI : IsScalarTower R S St := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk R x
  let f : M →ₗ[R] St := (tilde.toStalk M x).hom
  letI : IsLocalizedModule x.asIdeal.primeCompl f :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk M x
  have e₁ : (ModuleCat.extendScalars (StructureSheaf.toStalk R x).hom).obj M ≅ T :=
    (IsLocalizedModule.isBaseChange x.asIdeal.primeCompl S f).equiv.toModuleIso
  let smulT (r : S) (m : T) : T := r • m
  let smulN (r : S) (m : N) : N := r • m
  have e₂ : T ≃ₗ[S] N := by
    refine { AddEquiv.refl T with map_smul' := ?_ }
    intro r m
    change smulT r m = smulN r m
    apply stalk_pair_induction (tilde M) x (fun r m => smulT r m = smulN r m)
    intro U hx r m
    exact (PresheafOfModules.germ_smul (tilde M).val x U hx r m).symm.trans
      (stalk_germ_smul (tilde M) x U hx r m)
  exact e₁ ≪≫ e₂.toModuleIso

set_option maxHeartbeats 900000 in
lemma open_stalkMap_germ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) (U : X.Opens) (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) :
    (f.stalkMap x).hom ((Y.presheaf.germ (f ''ᵁ U) (f x) (by exact ⟨x, hx, rfl⟩)).hom r) =
      (X.presheaf.germ U x hx).hom ((f.appIso U).hom.hom r) := by
  have h : Y.presheaf.germ (f ''ᵁ U) (f x) (by exact ⟨x, hx, rfl⟩) ≫ f.stalkMap x =
      (f.appIso U).hom ≫ X.presheaf.germ U x hx := by
    rw [Scheme.Hom.appIso_hom, Category.assoc, TopCat.Presheaf.germ_res]
    exact LocallyRingedSpace.stalkMap_germ _ _ _ _
  exact ConcreteCategory.congr_hom h r

set_option maxHeartbeats 1000000 in
noncomputable def open_stalk_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (x : X) :
    (ModuleCat.restrictScalars (f.stalkMap x).hom).obj
      (moduleStalk ((Scheme.Modules.restrictFunctor f).obj M) x) ≅
      moduleStalk M (f x) := by
  let N := (Scheme.Modules.restrictFunctor f).obj M
  let t := (Scheme.Modules.restrictStalkNatIso f x).app M
  let e := asIso (f.stalkMap x)
  let a : moduleStalk N x ≃+ moduleStalk M (f x) :=
    AddEquiv.ofBijective t.hom.hom (ConcreteCategory.bijective_of_isIso t.hom)
  have hc (r : X.presheaf.stalk x) (m : moduleStalk N x) : a (r • m) = e.inv.hom r • a m := by
    apply stalk_pair_induction N x (fun r m => a (r • m) = e.inv.hom r • a m)
    intro U hx r m
    have hf := ConcreteCategory.congr_hom (Scheme.Modules.germ_restrictStalkNatIso_hom_app f x M hx)
    have h (m : Γ(N, U)) :
        a ((N.presheaf.germ U x hx).hom m) =
          (M.presheaf.germ (f ''ᵁ U) (f x) (by exact ⟨x, hx, rfl⟩)).hom
            ((Scheme.Modules.restrictAppIso f M U).hom.hom m) := hf m
    have hr : e.inv.hom ((X.presheaf.germ U x hx).hom r) =
        (Y.presheaf.germ (f ''ᵁ U) (f x) (by exact ⟨x, hx, rfl⟩)).hom ((f.appIso U).inv.hom r) := by
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      have hleft : e.hom.hom (e.inv.hom ((X.presheaf.germ U x hx).hom r)) =
          (X.presheaf.germ U x hx).hom r :=
        ConcreteCategory.congr_hom e.inv_hom_id _
      have happ : (f.appIso U).hom.hom ((f.appIso U).inv.hom r) = r :=
        ConcreteCategory.congr_hom (f.appIso U).inv_hom_id r
      exact hleft.trans (((open_stalkMap_germ f x U hx _).trans
        (congrArg (fun s : Γ(X, U) => (X.presheaf.germ U x hx).hom s) happ))).symm
    rw [← stalk_germ_smul, h, h, hr]
    have hmem : f x ∈ f ''ᵁ U := ⟨x, hx, rfl⟩
    exact (congrArg (fun m : Γ(M, f ''ᵁ U) => (M.presheaf.germ _ _ hmem).hom m)
      (Scheme.Modules.smul_restrictAppIso_hom_apply f M U r m)).trans
        (stalk_germ_smul M (f x) (f ''ᵁ U) hmem ((f.appIso U).inv.hom r)
          ((Scheme.Modules.restrictAppIso f M U).hom.hom m))
  let L := (ModuleCat.restrictScalars (f.stalkMap x).hom).obj (moduleStalk N x)
  let R := moduleStalk M (f x)
  have he : L ≃ₗ[Y.presheaf.stalk (f x)] R := by
    refine { a with map_smul' := ?_ }
    intro r m
    change a (e.hom.hom r • (show moduleStalk N x from m)) = r • a m
    rw [hc]
    have hr : e.inv.hom (e.hom.hom r) = r := ConcreteCategory.congr_hom e.hom_inv_id r
    rw [hr]
  exact he.toModuleIso

set_option maxHeartbeats 700000 in
lemma affine_charts_pair {X Y K : Scheme.{u}} (f : X ⟶ K) (g : Y ⟶ K)
    (z : (pullback f g : Scheme.{u})) :
    ∃ (A B : CommRingCat.{u}) (jX : Spec A ⟶ X) (jY : Spec B ⟶ Y)
      (jZ : pullback (jX ≫ f) (jY ≫ g) ⟶ pullback f g),
      IsOpenImmersion jX ∧ IsOpenImmersion jY ∧ IsOpenImmersion jZ ∧
      (∃ w, jZ w = z) ∧
      jZ ≫ pullback.fst f g = pullback.fst (jX ≫ f) (jY ≫ g) ≫ jX ∧
      jZ ≫ pullback.snd f g = pullback.snd (jX ≫ f) (jY ≫ g) ≫ jY := by
  let p := pullback.fst f g
  let q := pullback.snd f g
  have all_affine (W : Scheme.{u}) (x : W) :
      ∃ U : W.affineOpens, x ∈ (U : W.Opens) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [iSup_affineOpens_eq_top]
    exact TopologicalSpace.Opens.mem_top x
  obtain ⟨U, hzU⟩ := all_affine X (p z)
  obtain ⟨V, hzV⟩ := all_affine Y (q z)
  let a := U.2.fromSpec
  let b := V.2.fromSpec
  let j := pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 K) (by simp) (by simp)
  have h1 : j ≫ pullback.fst f g = pullback.fst (a ≫ f) (b ≫ g) ≫ a := by
    exact pullback.lift_fst _ _ _
  have h2 : j ≫ pullback.snd f g = pullback.snd (a ≫ f) (b ≫ g) ≫ b := by
    exact pullback.lift_snd _ _ _
  have ha : IsOpenImmersion a := U.2.isOpenImmersion_fromSpec
  have hb : IsOpenImmersion b := V.2.isOpenImmersion_fromSpec
  refine ⟨_, _, a, b, j, ha, hb, ?_, ?_, h1, h2⟩
  · exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      ha hb rfl rfl
  · have hu : p z ∈ Set.range a := by
      rw [U.2.range_fromSpec]
      exact hzU
    have hu' : z ∈ Set.range (pullback.fst p a) := by
      rw [Scheme.Pullback.range_fst]
      exact hu
    obtain ⟨s, hs⟩ := hu'
    let h := pullback.fst p a ≫ q
    have hv : h s ∈ Set.range b := by
      change q (pullback.fst p a s) ∈ Set.range b
      rw [hs, V.2.range_fromSpec]
      exact hzV
    have hv' : s ∈ Set.range (pullback.fst h b) := by
      rw [Scheme.Pullback.range_fst]
      exact hv
    obtain ⟨t, ht⟩ := hv'
    let u := pullback.fst h b ≫ pullback.snd p a
    let v := pullback.snd h b
    have hr : u ≫ a = (pullback.fst h b ≫ pullback.fst p a) ≫ p := by
      simpa [u, Category.assoc] using congrArg (pullback.fst h b ≫ ·) (pullback.condition (f := p) (g := a)).symm
    have hs' : v ≫ b = (pullback.fst h b ≫ pullback.fst p a) ≫ q := by
      simpa [v, h, Category.assoc] using (pullback.condition (f := h) (g := b)).symm
    have hcomp : u ≫ a ≫ f = v ≫ b ≫ g := by
      calc
        u ≫ a ≫ f = (pullback.fst h b ≫ pullback.fst p a) ≫ p ≫ f := by
          simpa only [Category.assoc] using congrArg (· ≫ f) hr
        _ = (pullback.fst h b ≫ pullback.fst p a) ≫ q ≫ g := by
          rw [show p ≫ f = q ≫ g from pullback.condition]
        _ = v ≫ b ≫ g := by
          simpa only [Category.assoc] using congrArg (· ≫ g) hs'.symm
    let m := pullback.lift (f := a ≫ f) (g := b ≫ g) u v hcomp
    have hm : m ≫ j = pullback.fst h b ≫ pullback.fst p a := by
      apply pullback.hom_ext
      · rw [Category.assoc, h1, ← Category.assoc]
        rw [show m ≫ pullback.fst (a ≫ f) (b ≫ g) = u from pullback.lift_fst _ _ _, hr]
      · rw [Category.assoc, h2, ← Category.assoc]
        rw [show m ≫ pullback.snd (a ≫ f) (b ≫ g) = v from pullback.lift_snd _ _ _, hs']
    refine ⟨m t, ?_⟩
    change (m ≫ j) t = z
    rw [hm]
    change pullback.fst p a (pullback.fst h b t) = z
    rw [ht, hs]

set_option maxHeartbeats 1000000 in
noncomputable def chart_pullback_iso {A T : CommRingCat.{u}} {X Z : Scheme.{u}}
    (a : Spec A ⟶ X) [IsOpenImmersion a] (j : Spec T ⟶ Z) [IsOpenImmersion j]
    (p : Z ⟶ X) (i : A ⟶ T) (h : j ≫ p = Spec.map i ≫ a)
    (E : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) E] :
    ((Scheme.Modules.restrictFunctor j).obj ((Scheme.Modules.pullback p).obj E)) ≅
      tilde ((ModuleCat.extendScalars i.hom).obj (moduleSpecΓFunctor.obj
        ((Scheme.Modules.restrictFunctor a).obj E))) := by
  let L := (Scheme.Modules.restrictFunctor a).obj E
  letI : SheafOfModules.IsQuasicoherent (R := (Spec A).ringCatSheaf) L := Scheme.Modules.isQuasicoherent_restrictFunctor a E
  let eL := asIso (Scheme.Modules.fromTildeΓ L)
  let eA := (Scheme.Modules.restrictFunctorIsoPullback a).app E
  exact ((Scheme.Modules.restrictFunctorIsoPullback j).app _) ≪≫
    ((Scheme.Modules.pullbackComp j p).app E) ≪≫
    ((Scheme.Modules.pullbackCongr h).app E) ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map i) a).app E).symm ≪≫
    ((Scheme.Modules.pullback (Spec.map i)).mapIso (eL ≪≫ eA).symm) ≪≫
    ((affine_pullback_tilde i).app (moduleSpecΓFunctor.obj L))

noncomputable def restrict_iso_extend {R S : CommRingCat.{u}} (e : R ≅ S) :
    ModuleCat.extendScalars e.inv.hom ≅ ModuleCat.restrictScalars e.hom.hom := by
  let E : R ≃+* S :=
    { e.hom.hom with
      invFun := e.inv.hom
      left_inv := fun x => ConcreteCategory.congr_hom e.hom_inv_id x
      right_inv := fun x => ConcreteCategory.congr_hom e.inv_hom_id x }
  exact (ModuleCat.extendRestrictScalarsAdj e.inv.hom).leftAdjointUniq
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv E).toAdjunction

set_option maxHeartbeats 1000000 in
lemma chart_tilde_stalk_flat {T : CommRingCat.{u}} (w : Spec T) :
    (StructureSheaf.toStalk T w).hom.Flat := by
  letI : w.asIdeal.IsPrime := w.isPrime
  let I := w.asIdeal.primeCompl
  let S := (Spec T).presheaf.stalk w
  letI : Algebra T S := (StructureSheaf.toStalk T w).hom.toAlgebra
  letI : IsLocalization I S := StructureSheaf.IsLocalization.to_stalk T w
  change Module.Flat T S
  exact IsLocalization.flat S I

set_option maxHeartbeats 1700000 in
lemma tor_on_affine_product_stalk {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {X Y Z : Scheme.{u}}
    (a : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion a]
    (b : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion b]
    (p : Z ⟶ X) (q : Z ⟶ Y)
    (j : Spec (CommRingCat.of (A ⊗[k] B)) ⟶ Z) [IsOpenImmersion j]
    (hp : j ≫ p = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom) ≫ a)
    (hq : j ≫ q = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom) ≫ b)
    (E : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) E]
    (F : Y.Modules) [SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) F]
    (w : Spec (CommRingCat.of (A ⊗[k] B))) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} (Z.presheaf.stalk (j w))) (n+1)).obj
      (moduleStalk ((Scheme.Modules.pullback p).obj E) (j w))).obj
        (moduleStalk ((Scheme.Modules.pullback q).obj F) (j w))) := by
  let T := CommRingCat.of (A ⊗[k] B)
  let iA := (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom
  let iB := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  let P := (moduleSpecΓFunctor (R := CommRingCat.of A)).obj ((Scheme.Modules.restrictFunctor a).obj E)
  let Q := (moduleSpecΓFunctor (R := CommRingCat.of B)).obj ((Scheme.Modules.restrictFunctor b).obj F)
  let P₀ := (ModuleCat.extendScalars iA).obj P
  let Q₀ := (ModuleCat.extendScalars iB).obj Q
  have hz : IsZero (((Tor (ModuleCat.{u} T) (n+1)).obj P₀).obj Q₀) :=
    tor_relative iB (tensor_incl_flat k A B) P₀ Q (tensor_incl_module_flat k A B P) n
  let l := (StructureSheaf.toStalk T w).hom
  let S := Z.presheaf.stalk (j w)
  let e := asIso (j.stalkMap w)
  have he : e.inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have hz' := tor_flat_baseChange l (chart_tilde_stalk_flat w) P₀ Q₀ (n+1) hz
  have hz'' := tor_flat_baseChange e.inv.hom he _ _ (n+1) hz'
  let P₁ := (ModuleCat.extendScalars l).obj P₀
  let Q₁ := (ModuleCat.extendScalars l).obj Q₀
  let E₁ := (Scheme.Modules.pullback p).obj E
  let F₁ := (Scheme.Modules.pullback q).obj F
  have eP : P₁ ≅ moduleStalk ((Scheme.Modules.restrictFunctor j).obj E₁) w :=
    tilde_stalk_iso P₀ w ≪≫ stalk_iso (chart_pullback_iso a j p (CommRingCat.ofHom iA) hp E).symm w
  have eQ : Q₁ ≅ moduleStalk ((Scheme.Modules.restrictFunctor j).obj F₁) w :=
    tilde_stalk_iso Q₀ w ≪≫ stalk_iso (chart_pullback_iso b j q (CommRingCat.ofHom iB) hq F).symm w
  have eM : (ModuleCat.extendScalars e.inv.hom).obj P₁ ≅ moduleStalk E₁ (j w) :=
    (ModuleCat.extendScalars e.inv.hom).mapIso eP ≪≫ (restrict_iso_extend e).app _ ≪≫ open_stalk_iso j E₁ w
  have eN : (ModuleCat.extendScalars e.inv.hom).obj Q₁ ≅ moduleStalk F₁ (j w) :=
    (ModuleCat.extendScalars e.inv.hom).mapIso eQ ≪≫ (restrict_iso_extend e).app _ ≪≫ open_stalk_iso j F₁ w
  exact hz''.of_iso ((((Tor (ModuleCat S) (n+1)).mapIso eM.symm).app _) ≪≫
    (((Tor (ModuleCat S) (n+1)).obj _).mapIso eN.symm))

set_option maxHeartbeats 1200000 in
lemma tor_scheme_product {k : Type u} [Field k] (X Y : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k))
    (E : X.Modules) (hE : IsCoherent E) (F : Y.Modules) (hF : IsCoherent F)
    (i : ℕ) (hi : 0 < i) (z : (pullback f g : Scheme.{u})) :
    IsZero (((Tor (ModuleCat.{u} ((pullback f g).presheaf.stalk z)) i).obj
      (moduleStalk ((Scheme.Modules.pullback (pullback.fst f g)).obj E) z)).obj
        (moduleStalk ((Scheme.Modules.pullback (pullback.snd f g)).obj F) z)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨A, B, a, b, j, ha, hb, hj, ⟨w, hw⟩, h1, h2⟩ := affine_charts_pair f g z
  letI : IsOpenImmersion a := ha
  letI : IsOpenImmersion b := hb
  letI : IsOpenImmersion j := hj
  let fa := (Scheme.Spec.preimage (a ≫ f)).unop
  let gb := (Scheme.Spec.preimage (b ≫ g)).unop
  letI : Algebra k A := fa.hom.toAlgebra
  letI : Algebra k B := gb.hom.toAlgebra
  let e := pullbackSpecIso k A B
  have hfa : Spec.map (CommRingCat.ofHom (algebraMap k A)) = a ≫ f := Scheme.Spec.map_preimage _
  have hgb : Spec.map (CommRingCat.ofHom (algebraMap k B)) = b ≫ g := Scheme.Spec.map_preimage _
  let c := pullback.congrHom hfa hgb
  let j' := e.inv ≫ c.hom ≫ j
  have hj' : IsOpenImmersion j' := by
    dsimp [j']
    infer_instance
  letI := hj'
  let w' := e.hom (c.inv w)
  have hw' : j' w' = z := by
    change (c.inv ≫ e.hom ≫ j') w = z
    rw [show c.inv ≫ e.hom ≫ j' = j by simp [j'], hw]
  have hc1 : c.hom ≫ pullback.fst (a ≫ f) (b ≫ g) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    change (pullback.congrHom hfa hgb).hom ≫ _ = _
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  have hc2 : c.hom ≫ pullback.snd (a ≫ f) (b ≫ g) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    change (pullback.congrHom hfa hgb).hom ≫ _ = _
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  have h1' : j' ≫ pullback.fst f g = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom) ≫ a := by
    simp only [j', Category.assoc, h1]
    rw [← Category.assoc c.hom, hc1, ← Category.assoc e.inv]
    exact congrArg (· ≫ a) (pullbackSpecIso_inv_fst k A B)
  have h2' : j' ≫ pullback.snd f g = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom) ≫ b := by
    simp only [j', Category.assoc, h2]
    rw [← Category.assoc c.hom, hc2, ← Category.assoc e.inv]
    exact congrArg (· ≫ b) (pullbackSpecIso_inv_snd k A B)
  letI := hE.1
  letI := hF.1
  rw [← hw']
  exact tor_on_affine_product_stalk (k := k) a b _ _ j' h1' h2' E F w' n

end Mo369542

theorem OMA.solution : @OMA.S_mo_369542.claim := by
  exact Mo369542.tor_scheme_product
