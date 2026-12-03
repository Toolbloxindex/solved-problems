-- sprint: S99
-- model: gpt-6.2-sol
-- The marked atlas extends the earlier factory retry 208eb860950643c3a3da1c43102494f8.

import OMAStatements.S_mo_363621

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_363621

universe u v

private theorem mo363621_affine_equiv {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    let g := Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop)
    letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
    letI : Algebra k Γ(Spec Γ(X, ⊤), ⊤) := (globalSectionsRingHom g).toAlgebra
    Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(Spec Γ(X, ⊤), ⊤)) := by
  let φ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop
  let g := Spec.map φ
  letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
  letI : Algebra k Γ(Spec Γ(X, ⊤), ⊤) := (globalSectionsRingHom g).toAlgebra
  refine ⟨(AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso Γ(X, ⊤)).commRingCatIsoToRingEquiv) ?_).symm⟩
  intro a
  change (Scheme.ΓSpecIso Γ(X, ⊤)).hom (globalSectionsRingHom g a) =
      globalSectionsRingHom f a
  have h := Scheme.ΓSpecIso_naturality φ
  have ha := congrArg
    (fun m : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(X, ⊤) =>
      m ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) h
  simpa [globalSectionsRingHom, g, φ, CommRingCat.comp_apply] using ha

private theorem mo363621_section_gluing {X : Scheme.{u}} (U : X.OpenCover.{v})
    (s : ∀ i, Γ(U.X i, ⊤))
    (hs : ∀ i j, (pullback.fst (U.f i) (U.f j)).appTop (s i) =
      (pullback.snd (U.f i) (U.f j)).appTop (s j)) :
    ∃! a : Γ(X, ⊤), ∀ i, (U.f i).appTop a = s i := by
  let R := CommRingCat.of (FreeCommRing PUnit.{u + 1})
  let t : R := FreeCommRing.of PUnit.unit
  let eval {Y : Scheme.{u}} (a : Γ(Y, ⊤)) : R ⟶ Γ(Y, ⊤) :=
    CommRingCat.ofHom (FreeCommRing.lift fun _ => a)
  let coord {Y : Scheme.{u}} (a : Γ(Y, ⊤)) : Y ⟶ Spec R :=
    Y.toSpecΓ ≫ Spec.map (eval a)
  have hc {Y : Scheme.{u}} (a : Γ(Y, ⊤)) :
      (coord a).appTop ((Scheme.ΓSpecIso R).inv t) = a := by
    change ((Scheme.ΓSpecIso R).inv ≫ (coord a).appTop) t = _
    dsimp only [coord]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    exact FreeCommRing.lift_of (fun _ => a) PUnit.unit
  have hn {Y Z : Scheme.{u}} (p : Y ⟶ Z) (a : Γ(Z, ⊤)) :
      p ≫ coord a = coord (p.appTop a) := by
    dsimp only [coord]
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply FreeCommRing.hom_ext
    intro i
    simp [eval, CommRingCat.hom_comp]
  let F (i : U.I₀) := coord (s i)
  have hF (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ F i = pullback.snd (U.f i) (U.f j) ≫ F j := by
    simp only [F, hn, hs]
  let G := U.glueMorphisms F hF
  have hG (i : U.I₀) : U.f i ≫ G = F i := U.ι_glueMorphisms F hF i
  have hres (i : U.I₀) : (U.f i).appTop (G.appTop ((Scheme.ΓSpecIso R).inv t)) = s i := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hG]
    exact hc (s i)
  refine ⟨_, hres, fun b hb => ?_⟩
  have hEq : coord b = G := U.hom_ext _ _ fun i => by rw [hn, hb i, hG]
  rw [← hEq, hc]

private theorem mo363621_sections_ext {X : Scheme.{u}} (U : X.OpenCover.{v})
    {a b : Γ(X, ⊤)} (h : ∀ i, (U.f i).appTop a = (U.f i).appTop b) : a = b := by
  have hcompat (i j : U.I₀) :
      (pullback.fst (U.f i) (U.f j)).appTop ((U.f i).appTop b) =
      (pullback.snd (U.f i) (U.f j)).appTop ((U.f j).appTop b) := by
    simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition]
  obtain ⟨c, _, hc⟩ := mo363621_section_gluing U _ hcompat
  exact (hc _ h).trans (hc _ fun _ => rfl).symm

private abbrev mo363621_closedAffine : AffineTargetMorphismProperty.{u} :=
  fun X _ f [_] => IsAffine X ∧ Function.Surjective f.appTop

private theorem mo363621_separated_cover {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (U : X.OpenCover.{v}) [∀ i, IsAffine (U.X i)]
    (hc : ∀ i j, IsClosedImmersion (pullback.mapDesc (U.f i) (U.f j) f)) :
    IsSeparated f := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  letI : HasAffineProperty (@IsClosedImmersion.{u}) mo363621_closedAffine :=
    IsClosedImmersion.hasAffineProperty
  letI : mo363621_closedAffine.IsLocal :=
    HasAffineProperty.isLocal_affineProperty (P := @IsClosedImmersion)
  apply (HasAffineProperty.diagonal_iff (Q := mo363621_closedAffine) @IsClosedImmersion).1
  apply AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := mo363621_closedAffine) f U
  intro i j
  exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion) (Q := mo363621_closedAffine)).1 (hc i j)

private theorem mo363621_smooth_cover {X S : Scheme.{u}} (g : X ⟶ S)
    (U : X.OpenCover.{v}) (h : ∀ i, Smooth (U.f i ≫ g)) : Smooth g := by
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u,u})
  exact IsZariskiLocalAtSource.of_openCover (P := @Smooth) U h

private structure Mo363621PatchFamily {C : Type u} [Category.{v} C] (J : Type v) (R : C) where
  chart : J → C
  base : J → C
  incl : ∀ i, base i ⟶ chart i
  root : ∀ i, base i ⟶ R
  incl_mono : ∀ i, Mono (incl i)
  root_mono : ∀ i, Mono (root i)

namespace Mo363621PatchFamily

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {J : Type v} {R : C}
variable (F : Mo363621PatchFamily J R) [DecidableEq J]

private instance (i : J) : Mono (F.incl i) := F.incl_mono i
private instance (i : J) : Mono (F.root i) := F.root_mono i

private noncomputable def ov (i j : J) : C :=
  if i = j then F.chart i else pullback (F.root i) (F.root j)

private theorem ov_eq (i : J) : F.ov i i = F.chart i := if_pos rfl
private theorem ov_ne {i j : J} (h : i ≠ j) :
    F.ov i j = pullback (F.root i) (F.root j) := if_neg h

private noncomputable def left (i j : J) : F.ov i j ⟶ F.chart i :=
  if h : i = j then eqToHom (if_pos h)
  else eqToHom (F.ov_ne h) ≫ pullback.fst (F.root i) (F.root j) ≫ F.incl i

private noncomputable def swap (i j : J) : F.ov i j ⟶ F.ov j i :=
  if h : i = j then by subst j; exact 𝟙 _
  else eqToHom (F.ov_ne h) ≫ (pullbackSymmetry (F.root i) (F.root j)).hom ≫
    eqToHom (F.ov_ne (Ne.symm h)).symm

private noncomputable def right (i j : J) : F.ov i j ⟶ F.chart j :=
  F.swap i j ≫ F.left j i

@[simp] private theorem left_same (i : J) : F.left i i = eqToHom (F.ov_eq i) :=
  dif_pos rfl

@[simp] private theorem swap_same (i : J) : F.swap i i = 𝟙 _ := dif_pos rfl

@[simp] private theorem right_same (i : J) : F.right i i = F.left i i := by
  simp [right]

private noncomputable def baseLeft {i j : J} (h : i ≠ j) : F.ov i j ⟶ F.base i :=
  eqToHom (F.ov_ne h) ≫ pullback.fst _ _

private noncomputable def baseRight {i j : J} (h : i ≠ j) : F.ov i j ⟶ F.base j :=
  eqToHom (F.ov_ne h) ≫ pullback.snd _ _

private theorem left_ne {i j : J} (h : i ≠ j) :
    F.left i j = F.baseLeft h ≫ F.incl i := by
  simp [left, h, baseLeft]

private theorem right_ne {i j : J} (h : i ≠ j) :
    F.right i j = F.baseRight h ≫ F.incl j := by
  simp [right, swap, h, left_ne (F := F) (Ne.symm h), baseLeft, baseRight]

private theorem roots_eq {i j : J} (h : i ≠ j) :
    F.baseLeft h ≫ F.root i = F.baseRight h ≫ F.root j := by
  simp only [baseLeft, baseRight, Category.assoc, pullback.condition]

private theorem swap_right (i j : J) : F.swap i j ≫ F.right j i = F.left i j := by
  by_cases h : i = j
  · subst j
    simp
  · simp [swap, h, right_ne (F := F) (Ne.symm h), left_ne (F := F) h, baseLeft, baseRight]

private instance (i j : J) : Mono (F.left i j) := by
  by_cases h : i = j
  · subst j
    rw [left_same]
    infer_instance
  · rw [left_ne F h, baseLeft]
    infer_instance

private instance (i : J) : IsIso (F.left i i) := by
  rw [left_same]
  infer_instance

private theorem third {Q : C} {i j k : J} (a : Q ⟶ F.ov i j) (b : Q ⟶ F.ov i k)
    (h : a ≫ F.left i j = b ≫ F.left i k) :
    ∃ c : Q ⟶ F.ov j k,
      c ≫ F.left j k = a ≫ F.right i j ∧ c ≫ F.right j k = b ≫ F.right i k := by
  by_cases hij : i = j
  · subst j
    exact ⟨b, h.symm.trans (by rw [right_same]), rfl⟩
  by_cases hik : i = k
  · subst k
    exact ⟨a ≫ F.swap i j, by simp only [Category.assoc, right],
      by simpa only [Category.assoc, swap_right, right_same] using h⟩
  by_cases hjk : j = k
  · subst k
    have hab : a = b := (cancel_mono (F.left i j)).1 h
    exact ⟨a ≫ F.right i j ≫ inv (F.left j j), by simp,
      by simp [← hab]⟩
  have he : a ≫ F.baseLeft hij = b ≫ F.baseLeft hik := by
    apply (cancel_mono (F.incl i)).1
    simpa only [Category.assoc, ← F.left_ne hij, ← F.left_ne hik] using h
  have hr : (a ≫ F.baseRight hij) ≫ F.root j = (b ≫ F.baseRight hik) ≫ F.root k := by
    calc
      _ = (a ≫ F.baseLeft hij) ≫ F.root i := by rw [Category.assoc, ← F.roots_eq hij, Category.assoc]
      _ = (b ≫ F.baseLeft hik) ≫ F.root i := by rw [he]
      _ = _ := by rw [Category.assoc, F.roots_eq hik, Category.assoc]
  refine ⟨pullback.lift _ _ hr ≫ eqToHom (F.ov_ne hjk).symm, ?_, ?_⟩
  · simp [F.left_ne hjk, F.right_ne hij, baseLeft, pullback.lift_fst_assoc]
  · simp [F.right_ne hjk, F.right_ne hik, baseRight, pullback.lift_snd_assoc]

private noncomputable def cycleMap (i j k : J) :
    pullback (F.left i j) (F.left i k) ⟶ pullback (F.left j k) (F.left j i) := by
  let a := pullback.fst (F.left i j) (F.left i k)
  let b := pullback.snd (F.left i j) (F.left i k)
  let h := F.third a b (pullback.condition (f := F.left i j) (g := F.left i k))
  exact pullback.lift (Classical.choose h) (a ≫ F.swap i j)
    ((Classical.choose_spec h).1.trans (by simp only [Category.assoc, right]))

private theorem cycle_fst_left (i j k : J) :
    F.cycleMap i j k ≫ pullback.fst _ _ ≫ F.left j k =
      pullback.fst _ _ ≫ F.right i j := by
  rw [← Category.assoc]
  simp only [cycleMap, pullback.lift_fst]
  exact (Classical.choose_spec (F.third _ _ pullback.condition)).1

private theorem cycle_snd (i j k : J) :
    F.cycleMap i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ F.swap i j := by
  simp only [cycleMap, pullback.lift_snd]

private theorem cycle_fst_right (i j k : J) :
    F.cycleMap i j k ≫ pullback.fst _ _ ≫ F.right j k =
      pullback.snd _ _ ≫ F.right i k := by
  rw [← Category.assoc]
  simp only [cycleMap, pullback.lift_fst]
  exact (Classical.choose_spec (F.third _ _ pullback.condition)).2

private theorem cycle_snd_right (i j k : J) :
    F.cycleMap i j k ≫ pullback.snd _ _ ≫ F.right j i =
      pullback.fst _ _ ≫ F.left i j := by
  rw [← Category.assoc, cycle_snd, Category.assoc, swap_right]

private theorem cycle_cocycle (i j k : J) :
    F.cycleMap i j k ≫ F.cycleMap j k i ≫ F.cycleMap k i j = 𝟙 _ := by
  apply pullback.hom_ext
  · apply (cancel_mono (F.left i j)).1
    simp only [Category.assoc, cycle_fst_left, cycle_fst_right, cycle_snd_right, Category.id_comp]
  · apply (cancel_mono (F.left i k)).1
    simp only [Category.assoc, cycle_fst_left, cycle_fst_right, cycle_snd_right, Category.id_comp,
      ← pullback.condition]

private noncomputable abbrev glueData : GlueData C where
  J := J
  U := F.chart
  V p := F.ov p.1 p.2
  f := F.left
  t := F.swap
  t_id := F.swap_same
  t' := F.cycleMap
  t_fac := F.cycle_snd
  cocycle := F.cycle_cocycle

private theorem maps_compatible {X : C} (q : R ⟶ X) (m : ∀ i, F.chart i ⟶ X)
    (hm : ∀ i, F.incl i ≫ m i = F.root i ≫ q) (i j : J) :
    F.left i j ≫ m i = (F.swap i j ≫ F.left j i) ≫ m j := by
  change F.left i j ≫ m i = F.right i j ≫ m j
  by_cases h : i = j
  · subst j
    rw [right_same]
  · simp only [left_ne F h, right_ne F h, Category.assoc, hm]
    simpa only [Category.assoc] using congrArg (fun m => m ≫ q) (F.roots_eq h)

private noncomputable abbrev schemeGlueData {J : Type u} {R : Scheme.{u}}
    [DecidableEq J] (F : Mo363621PatchFamily J R)
    (ho : ∀ i, IsOpenImmersion (F.incl i)) (hr : ∀ i, IsOpenImmersion (F.root i)) :
    Scheme.GlueData.{u} where
  toGlueData := F.glueData
  f_open := by
    intro i j
    change J at i j
    letI : ∀ i, IsOpenImmersion (F.incl i) := ho
    letI : ∀ i, IsOpenImmersion (F.root i) := hr
    change IsOpenImmersion (F.left i j)
    by_cases h : i = j
    · subst j
      rw [left_same]
      infer_instance
    · rw [left_ne F h]
      unfold baseLeft
      infer_instance

end Mo363621PatchFamily

private noncomputable def mo363621_gluedMap {X : Scheme.{u}} (D : Scheme.GlueData.{u})
    (m : ∀ i, D.U i ⟶ X)
    (hm : ∀ i j, D.f i j ≫ m i = (D.t i j ≫ D.f j i) ≫ m j) : D.glued ⟶ X :=
  Multicoequalizer.desc D.diagram X m (fun a => hm a.1 a.2)

private theorem mo363621_gluedMap_fac {X : Scheme.{u}} (D : Scheme.GlueData.{u})
    (m : ∀ i, D.U i ⟶ X)
    (hm : ∀ i j, D.f i j ≫ m i = (D.t i j ≫ D.f j i) ≫ m j) (i : D.J) :
    D.ι i ≫ mo363621_gluedMap D m hm = m i :=
  Multicoequalizer.π_desc D.diagram X m (fun a => hm a.1 a.2) i

private noncomputable def mo363621_patchPair {S : Scheme.{u}} (D : Scheme.GlueData.{u})
    (g : D.glued ⟶ S) (i j : D.J) :
    D.V (i, j) ⟶ pullback (D.ι i ≫ g) (D.ι j ≫ g) :=
  pullback.lift (D.f i j) (D.t i j ≫ D.f j i) (by
    simpa only [Category.assoc] using (D.glue_condition_assoc i j g).symm)


private theorem mo363621_patchPair_closed {S : Scheme.{u}} (D : Scheme.GlueData.{u})
    (g : D.glued ⟶ S) (i j : D.J)
    (h : IsClosedImmersion (mo363621_patchPair D g i j)) :
    IsClosedImmersion (pullback.mapDesc (D.ι i) (D.ι j) g) := by
  let ip : IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) :=
    IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)
  let e := ip.isoPullback
  have he : e.hom ≫ pullback.mapDesc (D.ι i) (D.ι j) g =
      mo363621_patchPair D g i j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.mapDesc, pullback.map, pullback.lift_fst, Category.comp_id,
        mo363621_patchPair, pullback.lift_fst, e, IsPullback.isoPullback_hom_fst]
    · simp only [Category.assoc, pullback.mapDesc, pullback.map, pullback.lift_snd, Category.comp_id,
        mo363621_patchPair, pullback.lift_snd, e, IsPullback.isoPullback_hom_snd]
  have hcomp : IsClosedImmersion (e.inv ≫ mo363621_patchPair D g i j) := by
    letI := h
    infer_instance
  rwa [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hcomp

private theorem mo363621_glue_separated {S : Scheme.{u}} [IsAffine S]
    (D : Scheme.GlueData.{u}) (g : D.glued ⟶ S)
    [hA : ∀ i : D.J, IsAffine (D.U i)]
    (h : ∀ i j : D.J, IsClosedImmersion (mo363621_patchPair D g i j)) : IsSeparated g := by
  let U := D.openCover
  letI : ∀ i, IsAffine (U.X i) := fun i => hA i
  apply mo363621_separated_cover g U
  intro i j
  change IsClosedImmersion (pullback.mapDesc (D.ι i) (D.ι j) g)
  exact mo363621_patchPair_closed D g i j (h i j)

private theorem mo363621_patchPair_closed_of_span {S : Scheme.{u}} [IsAffine S]
    (D : Scheme.GlueData.{u}) (g : D.glued ⟶ S) (i j : D.J)
    [IsAffine (D.U i)] [IsAffine (D.U j)] [IsAffine (D.V (i, j))]
    (hspan : ∀ B : Subring Γ(D.V (i, j), ⊤),
      (∀ a, (D.f i j).appTop a ∈ B) →
      (∀ b, (D.t i j ≫ D.f j i).appTop b ∈ B) → B = ⊤) :
    IsClosedImmersion (mo363621_patchPair D g i j) := by
  let m := mo363621_patchPair D g i j
  letI : HasAffineProperty (@IsClosedImmersion.{u}) mo363621_closedAffine :=
    IsClosedImmersion.hasAffineProperty
  haveI : IsAffine (pullback (D.ι i ≫ g) (D.ι j ≫ g)) := by
    infer_instance
  apply (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)
    (Q := mo363621_closedAffine)).2
  refine ⟨inferInstance, ?_⟩
  let B : Subring Γ(D.V (i, j), ⊤) := m.appTop.hom.range
  have hleft (a : Γ(D.U i, ⊤)) : (D.f i j).appTop a ∈ B := by
    refine ⟨(pullback.fst (D.ι i ≫ g) (D.ι j ≫ g)).appTop a, ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp only [m, mo363621_patchPair, pullback.lift_fst, pullback.lift_snd]
  have hright (b : Γ(D.U j, ⊤)) : (D.t i j ≫ D.f j i).appTop b ∈ B := by
    refine ⟨(pullback.snd (D.ι i ≫ g) (D.ι j ≫ g)).appTop b, ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp only [m, mo363621_patchPair, pullback.lift_fst, pullback.lift_snd]
  intro a
  change a ∈ B
  rw [hspan B hleft hright]
  exact Subring.mem_top a

private theorem mo363621_inverse_of_different_exponents
    {F : Type u} [Field F] (S : Subring F)
    {t x y xi : F} {n m : ℕ}
    (ht : t ≠ 0) (htS : t ∈ S) (hy : y ∈ S) (hxi : xi ∈ S)
    (hx : x * xi = 1) (hlt : n < m)
    (h : t ^ (n + 1) * x = t ^ (m + 1) * y) : t⁻¹ ∈ S := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = n + (d + 1) := ⟨m - n - 1, by omega⟩
  have he : x = t ^ (d + 1) * y := by
    apply mul_left_cancel₀ (pow_ne_zero (n + 1) ht)
    convert h using 1
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  have htinv : t⁻¹ = t ^ d * y * xi := by
    apply mul_left_cancel₀ ht
    rw [mul_inv_cancel₀ ht]
    calc
      1 = x * xi := hx.symm
      _ = _ := by rw [he, pow_succ]; ring
  rw [htinv]
  exact S.mul_mem (S.mul_mem (S.pow_mem htS _) hy) hxi

private theorem mo363621_marker_inverse
    {F : Type u} [Field F] (S : Subring F)
    {t x y xi yi a b : F} {n m : ℕ}
    (ht : t ≠ 0) (htS : t ∈ S) (hxS : x ∈ S) (hxiS : xi ∈ S)
    (hyS : y ∈ S) (hyiS : yi ∈ S)
    (hx : x * xi = 1) (hy : y * yi = 1)
    (hd : a = b → n ≠ m)
    (hconst : a ≠ b → (b - a)⁻¹ ∈ S)
    (h : a + t ^ (n + 1) * x = b + t ^ (m + 1) * y) : t⁻¹ ∈ S := by
  by_cases hab : a = b
  · have hxy : t ^ (n + 1) * x = t ^ (m + 1) * y := by
      exact add_left_cancel (hab ▸ h)
    rcases lt_or_gt_of_ne (hd hab) with hnm | hmn
    · exact mo363621_inverse_of_different_exponents S ht htS hyS hxiS hx hnm hxy
    · exact mo363621_inverse_of_different_exponents S ht htS hxS hyiS hy hmn hxy.symm
  · have hti : t⁻¹ = (t ^ n * x - t ^ m * y) * (b - a)⁻¹ := by
      apply mul_left_cancel₀ ht
      rw [mul_inv_cancel₀ ht]
      calc
        1 = (b - a) * (b - a)⁻¹ := (mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hab))).symm
        _ = _ := by
          have he : b - a = t * (t ^ n * x - t ^ m * y) := by
            rw [pow_succ, pow_succ] at h
            linear_combination -h
          rw [he]
          ring
    rw [hti]
    exact S.mul_mem (S.sub_mem (S.mul_mem (S.pow_mem htS _) hxS)
      (S.mul_mem (S.pow_mem htS _) hyS)) (hconst hab)


private def mo363621_localRing {F : Type u} [Field F] (A : Subring F) (a : F) : Subring F :=
  Subring.closure ((A : Set F) ∪ {a⁻¹})

private theorem mo363621_le_localRing {F : Type u} [Field F] (A : Subring F) (a : F) :
    A ≤ mo363621_localRing A a := fun _ hx => Subring.subset_closure (Or.inl hx)

private theorem mo363621_localRing_inv_mem {F : Type u} [Field F] (A : Subring F) (a : F) :
    a⁻¹ ∈ mo363621_localRing A a :=
  Subring.subset_closure (Or.inr rfl)

private theorem mo363621_localRing_le {F : Type u} [Field F] {A B : Subring F} {a : F}
    (h : A ≤ B) (ha : a⁻¹ ∈ B) : mo363621_localRing A a ≤ B := by
  apply Subring.closure_le.mpr
  rintro x (hx | hx)
  · exact h hx
  · have he : x = a⁻¹ := hx
    rwa [he]

private theorem mo363621_localRing_clear {F : Type u} [Field F]
    (A : Subring F) {a : F} (ha : a ∈ A) (ha0 : a ≠ 0)
    {x : F} (hx : x ∈ mo363621_localRing A a) : ∃ n : ℕ, x * a ^ n ∈ A := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · have he : x = a⁻¹ := hx
      exact ⟨1, by simp only [he, pow_one, inv_mul_cancel₀ ha0, A.one_mem]⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [pow_add, add_mul]
    convert A.add_mem (A.mul_mem hm (A.pow_mem ha n))
      (A.mul_mem hn (A.pow_mem ha m)) using 1 <;> ring
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa only [neg_mul] using A.neg_mem hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [pow_add]
    convert A.mul_mem hm hn using 1 <;> ring

private theorem mo363621_isLocalization_subring {F : Type u} [Field F]
    (A B : Subring F) (hAB : A ≤ B) (a : A) (ha : (a : F) ≠ 0)
    (hB : B = mo363621_localRing A (a : F)) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    IsLocalization.Away a B := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  apply IsLocalization.Away.mk
  · let ia : B := ⟨(a : F)⁻¹, by rw [hB]; exact mo363621_localRing_inv_mem A (a : F)⟩
    apply IsUnit.of_mul_eq_one ia
    apply Subtype.ext
    change (a : F) * (a : F)⁻¹ = 1
    exact mul_inv_cancel₀ ha
  · intro x
    have hx : (x : F) ∈ mo363621_localRing A (a : F) := hB ▸ x.property
    obtain ⟨n, hn⟩ := mo363621_localRing_clear A a.property ha hx
    exact ⟨n, ⟨_, hn⟩, Subtype.ext rfl⟩
  · intro b c h
    have he : b = c := Subtype.ext (congrArg (fun x : B => (x : F)) h)
    subst c
    exact ⟨0, rfl⟩

private theorem mo363621_subring_of_isLocalization {F : Type u} [Field F]
    (A B : Subring F) (hAB : A ≤ B) (a : A) (ha : (a : F) ≠ 0) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    IsLocalization.Away a B → B = mo363621_localRing A (a : F) := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  intro hl
  letI := hl
  apply le_antisymm
  · intro x hx
    let xB : B := ⟨x, hx⟩
    obtain ⟨⟨b, s⟩, he⟩ := IsLocalization.surj (Submonoid.powers a) xB
    obtain ⟨n, hn⟩ := s.property
    have heF : x * (a : F) ^ n = (b : F) := by
      have hF : x * ((s : A) : F) = (b : F) := congrArg Subtype.val he
      rw [← hn] at hF
      exact hF
    have eq : x = (b : F) * ((a : F)⁻¹) ^ n := by
      rw [← heF, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [eq]
    exact (mo363621_localRing A (a : F)).mul_mem
      (mo363621_le_localRing A (a : F) b.property)
      ((mo363621_localRing A (a : F)).pow_mem (mo363621_localRing_inv_mem A (a : F)) n)
  · refine mo363621_localRing_le hAB ?_
    have he : (a : F) * ((IsLocalization.Away.invSelf (S := B) a : B) : F) = 1 :=
      congrArg Subtype.val (IsLocalization.Away.mul_invSelf (S := B) a)
    have h := (IsLocalization.Away.invSelf (S := B) a : B).property
    have hi : ((IsLocalization.Away.invSelf (S := B) a : B) : F) = (a : F)⁻¹ := by
      apply mul_left_cancel₀ ha
      rw [he, mul_inv_cancel₀ ha]
    rwa [hi] at h

private noncomputable def mo363621_probePair {X T : Scheme.{u}} (U : X.OpenCover.{v})
    (p : ∀ i, T ⟶ U.X i) (r : T ⟶ X) (hr : ∀ i, p i ≫ U.f i = r) (i j : U.I₀) :
    T ⟶ pullback (U.f i) (U.f j) :=
  pullback.lift (p i) (p j) ((hr i).trans (hr j).symm)

private theorem mo363621_cover_range {X T : Scheme.{u}} (U : X.OpenCover.{v})
    [Nonempty U.I₀] (p : ∀ i, T ⟶ U.X i) (r : T ⟶ X) (hr : ∀ i, p i ≫ U.f i = r)
    (hi : ∀ i j, Function.Injective (mo363621_probePair U p r hr i j).appTop) :
    Set.range r.appTop = {z | ∀ i, z ∈ Set.range (p i).appTop} := by
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩ i
    refine ⟨(U.f i).appTop a, ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hr]
  · intro h
    choose a ha using h
    have hc (i j : U.I₀) :
        (pullback.fst (U.f i) (U.f j)).appTop (a i) =
          (pullback.snd (U.f i) (U.f j)).appTop (a j) := by
      apply hi i j
      simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        mo363621_probePair, pullback.lift_fst, pullback.lift_snd, ha]
    obtain ⟨b, hb, _⟩ := mo363621_section_gluing U a hc
    let i : U.I₀ := Classical.choice inferInstance
    refine ⟨b, ?_⟩
    rw [← hr i, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hb, ha]

private theorem mo363621_cover_injective {X T : Scheme.{u}} (U : X.OpenCover.{v})
    (p : ∀ i, T ⟶ U.X i) (r : T ⟶ X) (hr : ∀ i, p i ≫ U.f i = r)
    (hi : ∀ i, Function.Injective (p i).appTop) : Function.Injective r.appTop := by
  intro a b hab
  apply mo363621_sections_ext U
  intro i
  apply hi i
  rwa [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hr,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hr]


private noncomputable abbrev mo363621_specRing {F : Type u} [Field F] (A : Subring F) :
    Scheme.{u} := Spec (CommRingCat.of A)

private noncomputable def mo363621_specIncl {F : Type u} [Field F]
    {A B : Subring F} (h : A ≤ B) :
    mo363621_specRing B ⟶ mo363621_specRing A :=
  Spec.map (CommRingCat.ofHom (Subring.inclusion h))

@[simp] private theorem mo363621_specIncl_comp {F : Type u} [Field F]
    {A B C : Subring F} (hAB : A ≤ B) (hBC : B ≤ C) :
    mo363621_specIncl hBC ≫ mo363621_specIncl hAB =
      mo363621_specIncl (hAB.trans hBC) := by
  rw [mo363621_specIncl, mo363621_specIncl, ← Spec.map_comp]
  rfl

private theorem mo363621_specIncl_open {F : Type u} [Field F]
    {A B : Subring F} (hAB : A ≤ B) (a : A) (ha : (a : F) ≠ 0)
    (hB : B = mo363621_localRing A (a : F)) :
    IsOpenImmersion (mo363621_specIncl hAB) := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  letI : IsLocalization.Away a B := mo363621_isLocalization_subring A B hAB a ha hB
  exact IsOpenImmersion.of_isLocalization a

private theorem mo363621_localRing_mul_le_left {F : Type u} [Field F]
    (A : Subring F) {a b : F} (hb : b ∈ A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    mo363621_localRing A a ≤ mo363621_localRing A (a * b) := by
  apply mo363621_localRing_le (mo363621_le_localRing A _)
  have he : a⁻¹ = b * (a * b)⁻¹ := by
    field_simp
  rw [he]
  exact (mo363621_localRing A _).mul_mem
    (mo363621_le_localRing A _ hb) (mo363621_localRing_inv_mem A _)

private theorem mo363621_localRing_mul_le_right {F : Type u} [Field F]
    (A : Subring F) {a b : F} (ha : a ∈ A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    mo363621_localRing A b ≤ mo363621_localRing A (a * b) := by
  simpa only [mul_comm a b] using mo363621_localRing_mul_le_left A ha hb0 ha0

private theorem mo363621_localRing_localRing {F : Type u} [Field F]
    (A : Subring F) {a b : F} (ha : a ∈ A) (hb : b ∈ A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    mo363621_localRing (mo363621_localRing A a) b = mo363621_localRing A (a * b) := by
  apply le_antisymm
  · apply mo363621_localRing_le (mo363621_localRing_mul_le_left A hb ha0 hb0)
    exact mo363621_localRing_mul_le_right A ha ha0 hb0 (mo363621_localRing_inv_mem A b)
  · apply mo363621_localRing_le
      ((mo363621_le_localRing A _).trans (mo363621_le_localRing _ _))
    rw [mul_inv_rev]
    exact (mo363621_localRing (mo363621_localRing A a) b).mul_mem
      (mo363621_localRing_inv_mem _ _) (mo363621_le_localRing _ _ (mo363621_localRing_inv_mem _ _))

private theorem mo363621_inclusions_commute {F : Type u} [Field F]
    {A B C D : Subring F} (ab : A ≤ B) (ac : A ≤ C) (bd : B ≤ D) (cd : C ≤ D) :
    (Subring.inclusion cd).comp (Subring.inclusion ac) =
      (Subring.inclusion bd).comp (Subring.inclusion ab) :=
  RingHom.ext (fun _ => Subtype.ext rfl)

private theorem mo363621_pushout_away {R S Rm Sm : Type u}
    [CommRing R] [CommRing S] [CommRing Rm] [CommRing Sm] [Algebra R Rm] [Algebra S Sm]
    (x : R) (f : R →+* S) (fm : Rm →+* Sm)
    (h : fm.comp (algebraMap R Rm) = (algebraMap S Sm).comp f)
    [IsLocalization.Away x Rm] [IsLocalization.Away (f x) Sm] :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (algebraMap R Rm))
      (CommRingCat.ofHom (algebraMap S Sm)) (CommRingCat.ofHom fm) := by
  letI : IsLocalization ((Submonoid.powers x).map f) Sm := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f fm h (Submonoid.powers x)

set_option maxHeartbeats 2000000 in
private theorem mo363621_ringLoc_pair {F : Type u} [Field F]
    (A : Subring F) (a b : A) (ha : (a : F) ≠ 0) (hb : (b : F) ≠ 0) :
    IsPushout
      (CommRingCat.ofHom (Subring.inclusion (mo363621_le_localRing A (a : F))))
      (CommRingCat.ofHom (Subring.inclusion (mo363621_le_localRing A (b : F))))
      (CommRingCat.ofHom (Subring.inclusion (mo363621_localRing_mul_le_left A b.property ha hb)))
      (CommRingCat.ofHom (Subring.inclusion (mo363621_localRing_mul_le_right A a.property ha hb))) := by
  let L := mo363621_localRing A (a : F)
  let R := mo363621_localRing A (b : F)
  let P := mo363621_localRing A ((a : F) * (b : F))
  let l := Subring.inclusion (mo363621_le_localRing A (a : F))
  let r := Subring.inclusion (mo363621_le_localRing A (b : F))
  let f := Subring.inclusion (mo363621_localRing_mul_le_left A b.property ha hb)
  let g := Subring.inclusion (mo363621_localRing_mul_le_right A a.property ha hb)
  letI : Algebra A R := r.toAlgebra
  letI : Algebra L P := f.toAlgebra
  letI : IsLocalization.Away b R :=
    mo363621_isLocalization_subring A R _ b hb rfl
  letI : IsLocalization.Away (l b) P :=
    mo363621_isLocalization_subring L P _ (l b) hb
      (mo363621_localRing_localRing A a.property b.property ha hb).symm
  have h : g.comp r = f.comp l := mo363621_inclusions_commute _ _ _ _
  exact mo363621_pushout_away b l g h



private theorem mo363621_specLoc_pair {F : Type u} [Field F]
    (A : Subring F) (a b : A) (ha : (a : F) ≠ 0) (hb : (b : F) ≠ 0) :
    IsPullback
      (mo363621_specIncl (mo363621_localRing_mul_le_left A b.property ha hb))
      (mo363621_specIncl (mo363621_localRing_mul_le_right A a.property ha hb))
      (mo363621_specIncl (mo363621_le_localRing A (a : F)))
      (mo363621_specIncl (mo363621_le_localRing A (b : F))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (mo363621_ringLoc_pair A a b ha hb)

private def mo363621_coords {F : Type u} [Field F] (A : Subring F) (x y z : F) : Subring F :=
  Subring.closure ((A : Set F) ∪ {x, y, z})

private theorem mo363621_coords_le {F : Type u} [Field F] {A B : Subring F} {x y z : F}
    (h : A ≤ B) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    mo363621_coords A x y z ≤ B := by
  apply Subring.closure_le.mpr
  intro t ht
  rcases ht with ht | ht
  · exact h ht
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

private theorem mo363621_le_coords {F : Type u} [Field F] (A : Subring F) (x y z : F) :
    A ≤ mo363621_coords A x y z := fun _ h => Subring.subset_closure (Or.inl h)

private theorem mo363621_mem_coords₁ {F : Type u} [Field F] (A : Subring F) (x y z : F) :
    x ∈ mo363621_coords A x y z :=
  Subring.subset_closure (Or.inr (by simp))

private theorem mo363621_mem_coords₂ {F : Type u} [Field F] (A : Subring F) (x y z : F) :
    y ∈ mo363621_coords A x y z :=
  Subring.subset_closure (Or.inr (by simp))

private theorem mo363621_mem_coords₃ {F : Type u} [Field F] (A : Subring F) (x y z : F) :
    z ∈ mo363621_coords A x y z :=
  Subring.subset_closure (Or.inr (by simp))

private def mo363621_u {F : Type u} [Field F] (t g : F) : F := t * g⁻¹

private def mo363621_v {F : Type u} [Field F] (t y a : F) (n : ℕ) : F :=
  (y - a * t) * (t⁻¹) ^ (n + 2)

private abbrev mo363621_root {F : Type u} [Field F] (A : Subring F) (t y : F) :=
  mo363621_coords A t t⁻¹ y

private abbrev mo363621_chart {F : Type u} [Field F] (B : Subring F) (t y a g : F) (n : ℕ) :=
  mo363621_coords B (mo363621_u t g) (mo363621_v t y a n) (mo363621_v t y a n)⁻¹

private theorem mo363621_t_eq {F : Type u} [Field F] {t g : F} (hg : g ≠ 0) :
    t = g * mo363621_u t g := by
  unfold mo363621_u
  rw [mul_left_comm, mul_inv_cancel₀ hg, mul_one]

private theorem mo363621_y_eq {F : Type u} [Field F] {t y a : F} (n : ℕ) (ht : t ≠ 0) :
    y = t * (a + t ^ (n + 1) * mo363621_v t y a n) := by
  unfold mo363621_v
  have hp : t ^ (n + 2) * (t⁻¹) ^ (n + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  calc
    y = t * a + (y - a * t) * 1 := by ring
    _ = _ := by rw [← hp, pow_succ']; ring

private theorem mo363621_y_sub_inv {F : Type u} [Field F] {t y a : F} (n : ℕ)
    (ht : t ≠ 0) :
    (y - a * t)⁻¹ = (t⁻¹) ^ (n + 2) * (mo363621_v t y a n)⁻¹ := by
  unfold mo363621_v
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero ht)), one_mul]

private theorem mo363621_t_mem_chart {F : Type u} [Field F]
    (B : Subring F) {t y a g : F} (n : ℕ) (hg : g ∈ B) (hg0 : g ≠ 0) :
    t ∈ mo363621_chart B t y a g n := by
  have h : g * mo363621_u t g ∈ mo363621_chart B t y a g n :=
    (mo363621_chart B t y a g n).mul_mem
      (mo363621_le_coords _ _ _ _ hg) (mo363621_mem_coords₁ _ _ _ _)
  exact Eq.mp (congrArg (fun x : F => x ∈ mo363621_chart B t y a g n)
    (mo363621_t_eq (t := t) hg0).symm) h

private theorem mo363621_y_mem_of_chart {F : Type u} [Field F]
    {B C : Subring F} {t y a g : F} {n : ℕ} (ht : t ≠ 0)
    (ha : a ∈ B) (hg : g ∈ B) (hg0 : g ≠ 0)
    (hBC : mo363621_chart B t y a g n ≤ C) : y ∈ C := by
  have htC := hBC (mo363621_t_mem_chart B (t := t) (y := y) (a := a) n hg hg0)
  rw [mo363621_y_eq (y := y) (a := a) n ht]
  exact C.mul_mem htC (C.add_mem (hBC (mo363621_le_coords B _ _ _ ha))
    (C.mul_mem (C.pow_mem htC _) (hBC (mo363621_mem_coords₂ B _ _ _))))

private theorem mo363621_main_local {F : Type u} [Field F]
    (A B : Subring F) {t y a g h : F} (n : ℕ)
    (ht : t ≠ 0) (hy : y - a * t ≠ 0)
    (ha : a ∈ A) (haB : a ∈ B) (hh : h ∈ A) (hh0 : h ≠ 0) (hg : g ∈ B) (hg0 : g ≠ 0)
    (hbase : mo363621_localRing A h = mo363621_localRing B g) :
    mo363621_localRing (mo363621_chart B t y a g n) t =
      mo363621_localRing (mo363621_root A t y) (h * (y - a * t)) := by
  let R := mo363621_root A t y
  let S := mo363621_chart B t y a g n
  let P := mo363621_localRing R (h * (y - a * t))
  let Q := mo363621_localRing S t
  change Q = P
  have hRP : R ≤ P := mo363621_le_localRing _ _
  have hSQ : S ≤ Q := mo363621_le_localRing _ _
  have htR : t ∈ R := mo363621_mem_coords₁ _ _ _ _
  have htiR : t⁻¹ ∈ R := mo363621_mem_coords₂ _ _ _ _
  have hyR : y ∈ R := mo363621_mem_coords₃ _ _ _ _
  have hhyR : y - a * t ∈ R := R.sub_mem hyR (R.mul_mem (mo363621_le_coords _ _ _ _ ha) htR)
  have hAR : A ≤ R := mo363621_le_coords _ _ _ _
  have hBS : B ≤ S := mo363621_le_coords _ _ _ _
  have hgQ : g⁻¹ ∈ Q := by
    have e : g⁻¹ = mo363621_u t g * t⁻¹ := by
      unfold mo363621_u
      rw [mul_right_comm, mul_inv_cancel₀ ht, one_mul]
    rw [e]
    exact Q.mul_mem (hSQ (mo363621_mem_coords₁ _ _ _ _)) (mo363621_localRing_inv_mem _ _)
  have hBQ := mo363621_localRing_le (hBS.trans hSQ) hgQ
  rw [← hbase] at hBQ
  have htiQ : t⁻¹ ∈ Q := mo363621_localRing_inv_mem _ _
  have htQ : t ∈ Q := hSQ (mo363621_t_mem_chart B n hg hg0)
  have hyQ : y ∈ Q := mo363621_y_mem_of_chart ht haB hg hg0 hSQ
  symm
  apply le_antisymm
  · apply mo363621_localRing_le
      (mo363621_coords_le ((mo363621_le_localRing A h).trans hBQ) htQ htiQ hyQ)
    rw [mul_inv_rev, mo363621_y_sub_inv n ht]
    exact Q.mul_mem (Q.mul_mem (Q.pow_mem htiQ _) (hSQ (mo363621_mem_coords₃ _ _ _ _)))
      (hBQ (mo363621_localRing_inv_mem _ _))
  · have hhP : h⁻¹ ∈ P :=
      mo363621_localRing_mul_le_left R hhyR hh0 hy (mo363621_localRing_inv_mem _ _)
    have hAP := mo363621_localRing_le (hAR.trans hRP) hhP
    rw [hbase] at hAP
    have hviP : (mo363621_v t y a n)⁻¹ ∈ P := by
      unfold mo363621_v
      rw [mul_inv_rev, inv_pow, inv_inv]
      exact P.mul_mem (P.pow_mem (hRP htR) _)
        (mo363621_localRing_mul_le_right R (hAR hh) hh0 hy (mo363621_localRing_inv_mem _ _))
    apply mo363621_localRing_le _ (hRP htiR)
    apply mo363621_coords_le ((mo363621_le_localRing B g).trans hAP)
    · exact P.mul_mem (hRP htR) (hAP (mo363621_localRing_inv_mem _ _))
    · exact P.mul_mem (hRP hhyR) (P.pow_mem (hRP htiR) _)
    · exact hviP


private structure mo363621_SubringAtlas (F : Type u) [Field F] where
  J : Type u
  root : Subring F
  chart : J → Subring F
  rootElt : J → root
  chartElt : ∀ i, chart i
  root_ne : ∀ i, (rootElt i : F) ≠ 0
  chart_ne : ∀ i, (chartElt i : F) ≠ 0
  local_eq : ∀ i, mo363621_localRing (chart i) (chartElt i : F) =
    mo363621_localRing root (rootElt i : F)
  span : ∀ i j, i ≠ j → ∀ B : Subring F, chart i ≤ B → chart j ≤ B →
    mo363621_localRing root ((rootElt i : F) * (rootElt j : F)) ≤ B

namespace mo363621_SubringAtlas

variable {F : Type u} [Field F] (A : mo363621_SubringAtlas F)

private abbrev piece (i : A.J) : Subring F := mo363621_localRing A.root (A.rootElt i : F)

private theorem chart_le_piece (i : A.J) : A.chart i ≤ A.piece i := by
  change A.chart i ≤ mo363621_localRing A.root (A.rootElt i : F)
  rw [← A.local_eq i]
  exact mo363621_le_localRing _ _

private theorem root_le_piece (i : A.J) : A.root ≤ A.piece i :=
  mo363621_le_localRing _ _

private theorem chart_open (i : A.J) : IsOpenImmersion (mo363621_specIncl (A.chart_le_piece i)) :=
  mo363621_specIncl_open _ _ (A.chart_ne i) (A.local_eq i).symm

private theorem root_open (i : A.J) : IsOpenImmersion (mo363621_specIncl (A.root_le_piece i)) :=
  mo363621_specIncl_open _ _ (A.root_ne i) rfl

private noncomputable abbrev family : Mo363621PatchFamily A.J (mo363621_specRing A.root) where
  chart i := mo363621_specRing (A.chart i)
  base i := mo363621_specRing (A.piece i)
  incl i := mo363621_specIncl (A.chart_le_piece i)
  root i := mo363621_specIncl (A.root_le_piece i)
  incl_mono i := by
    letI := A.chart_open i
    infer_instance
  root_mono i := by
    letI := A.root_open i
    infer_instance

private noncomputable abbrev glue : Scheme.GlueData.{u} :=
  @Mo363621PatchFamily.schemeGlueData A.J (mo363621_specRing A.root)
    (Classical.decEq A.J) A.family A.chart_open A.root_open

private structure Pair (i j : A.J) where
  ring : Subring F
  left : A.chart i ≤ ring
  right : A.chart j ≤ ring
  iso : mo363621_specRing ring ≅ A.glue.V (i, j)
  facLeft : iso.hom ≫ A.glue.f i j = mo363621_specIncl left
  facRight : iso.hom ≫ A.glue.t i j ≫ A.glue.f j i = mo363621_specIncl right
  span : ∀ B : Subring F, A.chart i ≤ B → A.chart j ≤ B → ring ≤ B

set_option maxHeartbeats 500000 in
private noncomputable def pair (i j : A.J) : A.Pair i j := by
  classical
  by_cases h : i = j
  · subst j
    let eqv := A.family.ov_eq i
    refine ⟨A.chart i, le_rfl, le_rfl, eqToIso eqv.symm, ?_, ?_, fun _ h _ => h⟩
    · change eqToHom eqv.symm ≫ A.family.left i i = _
      rw [Mo363621PatchFamily.left_same, eqToHom_trans]
      have hr : CommRingCat.ofHom (Subring.inclusion (le_rfl : A.chart i ≤ A.chart i)) =
          𝟙 (CommRingCat.of (A.chart i)) := rfl
      rw [mo363621_specIncl, hr, Spec.map_id]
      rfl
    · change eqToHom eqv.symm ≫ A.family.right i i = _
      rw [Mo363621PatchFamily.right_same, Mo363621PatchFamily.left_same, eqToHom_trans]
      have hr : CommRingCat.ofHom (Subring.inclusion (le_rfl : A.chart i ≤ A.chart i)) =
          𝟙 (CommRingCat.of (A.chart i)) := rfl
      rw [mo363621_specIncl, hr, Spec.map_id]
      rfl
  · let ip := mo363621_specLoc_pair A.root (A.rootElt i) (A.rootElt j) (A.root_ne i) (A.root_ne j)
    let e := ip.isoPullback ≪≫ eqToIso (A.family.ov_ne h).symm
    let hl := mo363621_localRing_mul_le_left A.root (A.rootElt j).property (A.root_ne i) (A.root_ne j)
    let hr := mo363621_localRing_mul_le_right A.root (A.rootElt i).property (A.root_ne i) (A.root_ne j)
    refine ⟨_, (A.chart_le_piece i).trans hl, (A.chart_le_piece j).trans hr, e, ?_, ?_, A.span i j h⟩
    · change e.hom ≫ A.family.left i j = _
      rw [Mo363621PatchFamily.left_ne A.family h]
      simp only [e, Iso.trans_hom, eqToIso.hom, Mo363621PatchFamily.baseLeft,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        IsPullback.isoPullback_hom_fst_assoc]
      exact mo363621_specIncl_comp (A.chart_le_piece i) hl
    · change e.hom ≫ A.family.right i j = _
      rw [Mo363621PatchFamily.right_ne A.family h]
      simp only [e, Iso.trans_hom, eqToIso.hom, Mo363621PatchFamily.baseRight,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        IsPullback.isoPullback_hom_snd_assoc]
      exact mo363621_specIncl_comp (A.chart_le_piece j) hr

end mo363621_SubringAtlas

private noncomputable def mo363621_specProbe {F : Type u} [Field F] (A : Subring F) :
    Spec (CommRingCat.of F) ⟶ mo363621_specRing A :=
  Spec.map (CommRingCat.ofHom A.subtype)

@[simp] private theorem mo363621_specProbe_comp {F : Type u} [Field F]
    {A B : Subring F} (h : A ≤ B) :
    mo363621_specProbe B ≫ mo363621_specIncl h = mo363621_specProbe A := by
  rw [mo363621_specProbe, mo363621_specIncl, ← Spec.map_comp]
  rfl

private theorem mo363621_specProbe_injective {F : Type u} [Field F] (A : Subring F) :
    Function.Injective (mo363621_specProbe A).appTop := by
  intro a b hab
  apply ((Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective)
  apply Subtype.ext
  have he := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom A.subtype)
  dsimp only [mo363621_specProbe] at hab
  have h (c : Γ(mo363621_specRing A, ⊤)) :
      ((Scheme.ΓSpecIso (CommRingCat.of A)).hom c : F) =
        (Scheme.ΓSpecIso (CommRingCat.of F)).hom
          ((Spec.map (CommRingCat.ofHom A.subtype)).appTop c) := by
    exact (congrArg (fun m => m c) he).symm
  change ((Scheme.ΓSpecIso (CommRingCat.of A)).hom a : F) = 
    ((Scheme.ΓSpecIso (CommRingCat.of A)).hom b : F)
  rw [h a, h b, hab]

private theorem mo363621_specProbe_range {F : Type u} [Field F] (A : Subring F) :
    Set.range ((mo363621_specProbe A).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
      (A : Set F) := by
  have he := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom A.subtype)
  change Set.range ((Spec.map (CommRingCat.ofHom A.subtype)).appTop ≫ _) = _
  rw [he]
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ((Scheme.ΓSpecIso (CommRingCat.of A)).hom c).property
  · intro hx
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).inv ⟨x, hx⟩, ?_⟩
    rw [CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := (Scheme.ΓSpecIso (CommRingCat.of A)).inv),
      Iso.inv_hom_id]
    rfl


private theorem mo363621_specIncl_coord {F : Type u} [Field F] {A B : Subring F}
    (h : A ≤ B) (a : Γ(mo363621_specRing A, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom ((mo363621_specIncl h).appTop a) =
      Subring.inclusion h ((Scheme.ΓSpecIso (CommRingCat.of A)).hom a) := by
  exact congrArg (fun m => m a) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (Subring.inclusion h)))

namespace mo363621_SubringAtlas

variable {F : Type u} [Field F] (A : mo363621_SubringAtlas F)

private theorem pair_closed {S : Scheme.{u}} [IsAffine S] (g : A.glue.glued ⟶ S)
    (i j : A.J) : IsClosedImmersion (mo363621_patchPair A.glue g i j) := by
  let P := A.pair i j
  haveI : IsAffine (A.glue.U i) := inferInstanceAs (IsAffine (mo363621_specRing (A.chart i)))
  haveI : IsAffine (A.glue.U j) := inferInstanceAs (IsAffine (mo363621_specRing (A.chart j)))
  haveI : IsAffine (A.glue.V (i, j)) := IsAffine.of_isIso P.iso.inv
  apply mo363621_patchPair_closed_of_span
  intro B hL hR
  letI : IsIso P.iso.hom := inferInstance
  letI : IsIso P.iso.hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map P.iso.hom.op))
  let ρ := ((asIso P.iso.hom.appTop).commRingCatIsoToRingEquiv).trans
    ((Scheme.ΓSpecIso (CommRingCat.of P.ring)).commRingCatIsoToRingEquiv)
  let ρR := P.ring.subtype.comp ρ.toRingHom
  let C := B.map ρR
  have hinj : Function.Injective ρR := Subtype.val_injective.comp ρ.injective
  have hleft : A.chart i ≤ C := by
    intro x hx
    let a := (Scheme.ΓSpecIso (CommRingCat.of (A.chart i))).inv ⟨x, hx⟩
    refine ⟨(A.glue.f i j).appTop a, hL a, ?_⟩
    change ((Scheme.ΓSpecIso (CommRingCat.of P.ring)).hom
      (P.iso.hom.appTop ((A.glue.f i j).appTop a)) : F) = x
    have hcomp : P.iso.hom.appTop ((A.glue.f i j).appTop a) =
        (mo363621_specIncl P.left).appTop a := by
      change ((A.glue.f i j).appTop ≫ P.iso.hom.appTop) a = _
      rw [← Scheme.Hom.comp_appTop, P.facLeft]
    rw [hcomp, mo363621_specIncl_coord]
    change ((Scheme.ΓSpecIso (CommRingCat.of (A.chart i))).hom a : F) = _
    dsimp only [a]
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  have hright : A.chart j ≤ C := by
    intro x hx
    let a := (Scheme.ΓSpecIso (CommRingCat.of (A.chart j))).inv ⟨x, hx⟩
    refine ⟨(A.glue.t i j ≫ A.glue.f j i).appTop a, hR a, ?_⟩
    change ((Scheme.ΓSpecIso (CommRingCat.of P.ring)).hom
      (P.iso.hom.appTop ((A.glue.t i j ≫ A.glue.f j i).appTop a)) : F) = x
    have hcomp : P.iso.hom.appTop ((A.glue.t i j ≫ A.glue.f j i).appTop a) =
        (mo363621_specIncl P.right).appTop a := by
      change (((A.glue.t i j ≫ A.glue.f j i).appTop) ≫ P.iso.hom.appTop) a = _
      rw [← Scheme.Hom.comp_appTop, P.facRight]
    rw [hcomp, mo363621_specIncl_coord]
    change ((Scheme.ΓSpecIso (CommRingCat.of (A.chart j))).hom a : F) = _
    dsimp only [a]
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  apply top_unique
  intro b _
  obtain ⟨c, hc, hcb⟩ := P.span C hleft hright (ρ b).property
  exact (hinj hcb) ▸ hc

variable [Nonempty A.J]

private noncomputable def gluedProbe : Spec (CommRingCat.of F) ⟶ A.glue.glued :=
  let i : A.J := Classical.choice inferInstance
  mo363621_specProbe (A.chart i) ≫ A.glue.ι i

private theorem probe_fac (i : A.J) :
    mo363621_specProbe (A.chart i) ≫ A.glue.ι i = A.gluedProbe := by
  let j : A.J := Classical.choice inferInstance
  let P := A.pair i j
  change _ = mo363621_specProbe (A.chart j) ≫ A.glue.ι j
  have hL : mo363621_specProbe P.ring ≫ P.iso.hom ≫ A.glue.f i j =
      mo363621_specProbe (A.chart i) := by
    rw [P.facLeft]
    exact mo363621_specProbe_comp P.left
  have hR : mo363621_specProbe P.ring ≫ P.iso.hom ≫ A.glue.t i j ≫ A.glue.f j i =
      mo363621_specProbe (A.chart j) := by
    rw [P.facRight]
    exact mo363621_specProbe_comp P.right
  rw [← hL, ← hR]
  simpa only [Category.assoc] using congrArg (fun f => mo363621_specProbe P.ring ≫ P.iso.hom ≫ f)
    (A.glue.glue_condition i j).symm

private theorem overlap_probe_injective (i j : A.glue.openCover.I₀) :
    Function.Injective (mo363621_probePair A.glue.openCover
      (fun i => mo363621_specProbe (A.chart i)) A.gluedProbe A.probe_fac i j).appTop := by
  let P := A.pair i j
  let ip : IsPullback (A.glue.f i j) (A.glue.t i j ≫ A.glue.f j i)
      (A.glue.ι i) (A.glue.ι j) := IsPullback.of_isLimit (A.glue.vPullbackConeIsLimit i j)
  let L : pullback (A.glue.ι i) (A.glue.ι j) ⟶ A.glue.U i := pullback.fst _ _
  let R : pullback (A.glue.ι i) (A.glue.ι j) ⟶ A.glue.U j := pullback.snd _ _
  let e : mo363621_specRing P.ring ≅ pullback (A.glue.ι i) (A.glue.ι j) := P.iso ≪≫ ip.isoPullback
  let a := mo363621_specProbe (A.chart i)
  let b := mo363621_specProbe (A.chart j)
  let w : a ≫ A.glue.ι i = b ≫ A.glue.ι j := (A.probe_fac i).trans (A.probe_fac j).symm
  have hL : (mo363621_specProbe P.ring ≫ e.hom) ≫ L = a := by
    change (mo363621_specProbe P.ring ≫ (P.iso ≪≫ ip.isoPullback).hom) ≫
      pullback.fst (A.glue.ι i) (A.glue.ι j) = a
    calc
      _ = mo363621_specProbe P.ring ≫ mo363621_specIncl P.left := by
        simp only [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst, P.facLeft]
      _ = a := mo363621_specProbe_comp P.left
  have hR : (mo363621_specProbe P.ring ≫ e.hom) ≫ R = b := by
    change (mo363621_specProbe P.ring ≫ (P.iso ≪≫ ip.isoPullback).hom) ≫
      pullback.snd (A.glue.ι i) (A.glue.ι j) = b
    calc
      _ = mo363621_specProbe P.ring ≫ mo363621_specIncl P.right := by
        simp only [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd]
        simpa only [Category.assoc] using
          congrArg (fun t => mo363621_specProbe P.ring ≫ t) P.facRight
      _ = b := mo363621_specProbe_comp P.right
  have h : pullback.lift a b w = mo363621_specProbe P.ring ≫ e.hom :=
    pullback.hom_ext ((pullback.lift_fst a b w).trans hL.symm)
      ((pullback.lift_snd a b w).trans hR.symm)
  have he : Function.Injective (mo363621_specProbe P.ring ≫ e.hom).appTop := by
    rw [Scheme.Hom.comp_appTop]
    letI : IsIso e.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op))
    exact (mo363621_specProbe_injective _).comp
      ((asIso e.hom.appTop).commRingCatIsoToRingEquiv.injective)
  have hx : Function.Injective (pullback.lift a b w).appTop := h ▸ he
  exact hx

private theorem probe_injective : Function.Injective A.gluedProbe.appTop :=
  mo363621_cover_injective A.glue.openCover (fun i => mo363621_specProbe (A.chart i))
    A.gluedProbe A.probe_fac (fun i => mo363621_specProbe_injective _)

private theorem probe_range :
    Set.range (A.gluedProbe.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
      {x | ∀ i, x ∈ A.chart i} := by
  letI : Nonempty A.glue.openCover.I₀ := inferInstanceAs (Nonempty A.J)
  have h := mo363621_cover_range A.glue.openCover
    (fun i => mo363621_specProbe (A.chart i)) A.gluedProbe A.probe_fac A.overlap_probe_injective
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  ext x
  constructor
  · rintro ⟨a, rfl⟩ i
    have ha : A.gluedProbe.appTop a ∈ Set.range A.gluedProbe.appTop := ⟨a, rfl⟩
    rw [h] at ha
    obtain ⟨b, hb⟩ := ha i
    change (A.gluedProbe.appTop ≫ e.hom) a ∈ (A.chart i : Set F)
    rw [← mo363621_specProbe_range]
    refine ⟨b, ?_⟩
    change e.hom ((mo363621_specProbe (A.chart i)).appTop b) = e.hom (A.gluedProbe.appTop a)
    exact congrArg e.hom hb
  · intro hx
    let z := e.inv x
    have hz : z ∈ Set.range A.gluedProbe.appTop := by
      rw [h]
      intro i
      have hh : x ∈ (A.chart i : Set F) := hx i
      rw [← mo363621_specProbe_range] at hh
      obtain ⟨b, hb⟩ := hh
      refine ⟨b, ?_⟩
      apply e.commRingCatIsoToRingEquiv.injective
      change ((mo363621_specProbe (A.chart i)).appTop ≫ e.hom) b = _
      rw [hb]
      exact (e.commRingCatIsoToRingEquiv.apply_symm_apply x).symm
    obtain ⟨a, ha⟩ := hz
    refine ⟨a, ?_⟩
    rw [CommRingCat.comp_apply, ha]
    dsimp only [z]
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl

end mo363621_SubringAtlas


private inductive mo363621_MarkIndex (J : Type u)
  | root
  | yUnit
  | inverse
  | marked (i : J)

private structure mo363621_MarkedRings (k F : Type u) [Field k] [Field F] where
  J : Type u
  scalar : k →+* F
  A : Subring F
  B : J → Subring F
  kA : ∀ c, scalar c ∈ A
  kB : ∀ i c, scalar c ∈ B i
  t : F
  y : F
  t_ne : t ≠ 0
  y_ne : y ≠ 0
  label : J → k × ℕ
  label_inj : Function.Injective label
  y_sub_ne : ∀ i, y - scalar (label i).1 * t ≠ 0
  g : ∀ i, B i
  h : J → A
  g_ne : ∀ i, (g i : F) ≠ 0
  h_ne : ∀ i, (h i : F) ≠ 0
  opens : ∀ i, mo363621_localRing A (h i : F) = mo363621_localRing (B i) (g i : F)

namespace mo363621_MarkedRings

open mo363621_MarkIndex

variable {k F : Type u} [Field k] [Field F] (M : mo363621_MarkedRings k F)

private abbrev a (i : M.J) : F := M.scalar (M.label i).1
private abbrev n (i : M.J) : ℕ := (M.label i).2
private abbrev R := mo363621_root M.A M.t M.y
private abbrev U := mo363621_coords M.A M.t M.y M.y⁻¹
private abbrev V := mo363621_coords M.A M.t⁻¹ M.y⁻¹ 0
private abbrev C (i : M.J) := mo363621_chart (M.B i) M.t M.y (M.a i) (M.g i : F) (M.n i)
private abbrev v (i : M.J) := mo363621_v M.t M.y (M.a i) (M.n i)

private theorem local_one (B : Subring F) : mo363621_localRing B (1 : F) = B :=
  le_antisymm (mo363621_localRing_le le_rfl (by simpa using B.one_mem)) (mo363621_le_localRing _ _)

private theorem local_yUnit :
    mo363621_localRing M.U M.t = mo363621_localRing M.R M.y := by
  let L := mo363621_localRing M.U M.t
  let H := mo363621_localRing M.R M.y
  have hL : M.U ≤ L := mo363621_le_localRing _ _
  have hH : M.R ≤ H := mo363621_le_localRing _ _
  apply le_antisymm
  · apply mo363621_localRing_le _ (hH (mo363621_mem_coords₂ _ _ _ _))
    exact mo363621_coords_le ((mo363621_le_coords _ _ _ _).trans hH)
      (hH (mo363621_mem_coords₁ _ _ _ _)) (hH (mo363621_mem_coords₃ _ _ _ _))
      (mo363621_localRing_inv_mem _ _)
  · apply mo363621_localRing_le _ (hL (mo363621_mem_coords₃ _ _ _ _))
    exact mo363621_coords_le ((mo363621_le_coords _ _ _ _).trans hL)
      (hL (mo363621_mem_coords₁ _ _ _ _)) (mo363621_localRing_inv_mem _ _)
      (hL (mo363621_mem_coords₂ _ _ _ _))

private theorem inv_inverse : (M.t⁻¹ * M.y⁻¹)⁻¹ = M.y * M.t := by
  rw [mul_inv_rev, inv_inv, inv_inv]

private theorem local_inverse :
    mo363621_localRing M.V (M.t⁻¹ * M.y⁻¹) = mo363621_localRing M.R M.y := by
  let L := mo363621_localRing M.V (M.t⁻¹ * M.y⁻¹)
  let H := mo363621_localRing M.R M.y
  have hL : M.V ≤ L := mo363621_le_localRing _ _
  have hH : M.R ≤ H := mo363621_le_localRing _ _
  have hyt : M.y * M.t ∈ L := by
    rw [← M.inv_inverse]
    exact mo363621_localRing_inv_mem _ _
  have hti : M.t⁻¹ ∈ L := hL (mo363621_mem_coords₁ _ _ _ _)
  have hyi : M.y⁻¹ ∈ L := hL (mo363621_mem_coords₂ _ _ _ _)
  have ht : M.t ∈ L := by
    have h := L.mul_mem hyi hyt
    rwa [← mul_assoc, inv_mul_cancel₀ M.y_ne, one_mul] at h
  have hy : M.y ∈ L := by
    have h := L.mul_mem hyt hti
    rwa [mul_assoc, mul_inv_cancel₀ M.t_ne, mul_one] at h
  apply le_antisymm
  · apply mo363621_localRing_le
    · exact mo363621_coords_le ((mo363621_le_coords _ _ _ _).trans hH)
        (hH (mo363621_mem_coords₂ _ _ _ _)) (mo363621_localRing_inv_mem _ _) H.zero_mem
    · rw [M.inv_inverse]
      exact H.mul_mem (hH (mo363621_mem_coords₃ _ _ _ _)) (hH (mo363621_mem_coords₁ _ _ _ _))
  · exact mo363621_localRing_le
      (mo363621_coords_le ((mo363621_le_coords _ _ _ _).trans hL) ht hti hy) hyi

private def charts : mo363621_MarkIndex M.J → Subring F
  | root => M.R
  | yUnit => M.U
  | inverse => M.V
  | marked i => M.C i

private def rootElt : mo363621_MarkIndex M.J → M.R
  | root => 1
  | yUnit => ⟨M.y, mo363621_mem_coords₃ _ _ _ _⟩
  | inverse => ⟨M.y, mo363621_mem_coords₃ _ _ _ _⟩
  | marked i => ⟨(M.h i : F) * (M.y - M.a i * M.t),
      M.R.mul_mem (mo363621_le_coords _ _ _ _ (M.h i).property)
        (M.R.sub_mem (mo363621_mem_coords₃ _ _ _ _)
          (M.R.mul_mem (mo363621_le_coords _ _ _ _ (M.kA _)) (mo363621_mem_coords₁ _ _ _ _)))⟩

private def chartElt : (i : mo363621_MarkIndex M.J) → M.charts i
  | root => 1
  | yUnit => ⟨M.t, mo363621_mem_coords₁ _ _ _ _⟩
  | inverse => ⟨M.t⁻¹ * M.y⁻¹,
      M.V.mul_mem (mo363621_mem_coords₁ _ _ _ _) (mo363621_mem_coords₂ _ _ _ _)⟩
  | marked i => ⟨M.t, mo363621_t_mem_chart _ _ (M.g i).property (M.g_ne i)⟩

private theorem local_eq (i : mo363621_MarkIndex M.J) :
    mo363621_localRing (M.charts i) (M.chartElt i : F) =
      mo363621_localRing M.R (M.rootElt i : F) := by
  cases i with
  | root => rfl
  | yUnit => exact M.local_yUnit
  | inverse => exact M.local_inverse
  | marked i =>
    exact mo363621_main_local M.A (M.B i) (M.n i) M.t_ne (M.y_sub_ne i)
      (M.kA _) (M.kB i _) (M.h i).property (M.h_ne i) (M.g i).property (M.g_ne i) (M.opens i)

private theorem root_ne (i : mo363621_MarkIndex M.J) : (M.rootElt i : F) ≠ 0 := by
  cases i with
  | root => exact one_ne_zero
  | yUnit | inverse => exact M.y_ne
  | marked i => exact mul_ne_zero (M.h_ne i) (M.y_sub_ne i)

private theorem chart_ne (i : mo363621_MarkIndex M.J) : (M.chartElt i : F) ≠ 0 := by
  cases i with
  | root => exact one_ne_zero
  | yUnit | marked => exact M.t_ne
  | inverse => exact mul_ne_zero (inv_ne_zero M.t_ne) (inv_ne_zero M.y_ne)

private theorem main_ty (i : M.J) {B : Subring F} (hb : M.C i ≤ B) :
    M.t ∈ B ∧ M.y ∈ B :=
  ⟨hb (mo363621_t_mem_chart _ _ (M.g i).property (M.g_ne i)),
    mo363621_y_mem_of_chart M.t_ne (M.kB i _) (M.g i).property (M.g_ne i) hb⟩

private theorem yUnit_main_inverse (i : M.J) {B : Subring F} (hU : M.U ≤ B) (hC : M.C i ≤ B) :
    M.t⁻¹ ∈ B := by
  have ht := (M.main_ty i hC).1
  have h : M.y⁻¹ * (M.a i + M.t ^ (M.n i + 1) * M.v i) ∈ B :=
    B.mul_mem (hU (mo363621_mem_coords₃ _ _ _ _))
      (B.add_mem (hC (mo363621_le_coords _ _ _ _ (M.kB i _)))
        (B.mul_mem (B.pow_mem ht _) (hC (mo363621_mem_coords₂ _ _ _ _))))
  suffices M.t⁻¹ = M.y⁻¹ * (M.a i + M.t ^ (M.n i + 1) * M.v i) by rwa [this]
  apply mul_left_cancel₀ M.t_ne
  rw [mul_inv_cancel₀ M.t_ne, mul_left_comm, ← mo363621_y_eq (M.n i) M.t_ne,
    inv_mul_cancel₀ M.y_ne]

private theorem main_main_inverse (i j : M.J) (hij : i ≠ j) {B : Subring F}
    (hi : M.C i ≤ B) (hj : M.C j ≤ B) : M.t⁻¹ ∈ B := by
  have ht := (M.main_ty i hi).1
  have he : M.a i + M.t ^ (M.n i + 1) * M.v i =
      M.a j + M.t ^ (M.n j + 1) * M.v j := by
    apply mul_left_cancel₀ M.t_ne
    rw [← mo363621_y_eq (M.n i) M.t_ne, ← mo363621_y_eq (M.n j) M.t_ne]
  apply mo363621_marker_inverse B M.t_ne ht
    (hi (mo363621_mem_coords₂ _ _ _ _)) (hi (mo363621_mem_coords₃ _ _ _ _))
    (hj (mo363621_mem_coords₂ _ _ _ _)) (hj (mo363621_mem_coords₃ _ _ _ _))
    (mul_inv_cancel₀ (mul_ne_zero (M.y_sub_ne i) (pow_ne_zero _ (inv_ne_zero M.t_ne))))
    (mul_inv_cancel₀ (mul_ne_zero (M.y_sub_ne j) (pow_ne_zero _ (inv_ne_zero M.t_ne))))
    _ _ he
  · intro hae hne
    exact hij (M.label_inj (Prod.ext (M.scalar.injective hae) hne))
  · intro _
    have h := hi (mo363621_le_coords _ _ _ _
      (M.kB i (((M.label j).1 - (M.label i).1)⁻¹)))
    simpa only [map_inv₀, map_sub] using h

private theorem pair_coords (i j : mo363621_MarkIndex M.J) (hij : i ≠ j) {B : Subring F}
    (hi : M.charts i ≤ B) (hj : M.charts j ≤ B) : M.t ∈ B ∧ M.t⁻¹ ∈ B ∧ M.y ∈ B := by
  have hR (h : M.R ≤ B) : M.t ∈ B ∧ M.t⁻¹ ∈ B ∧ M.y ∈ B :=
    ⟨h (mo363621_mem_coords₁ _ _ _ _), h (mo363621_mem_coords₂ _ _ _ _),
      h (mo363621_mem_coords₃ _ _ _ _)⟩
  have hUV (h : M.U ≤ B) (h' : M.V ≤ B) : M.t ∈ B ∧ M.t⁻¹ ∈ B ∧ M.y ∈ B :=
    ⟨h (mo363621_mem_coords₁ _ _ _ _), h' (mo363621_mem_coords₁ _ _ _ _),
      h (mo363621_mem_coords₂ _ _ _ _)⟩
  have hUC (l : M.J) (h : M.U ≤ B) (h' : M.C l ≤ B) :
      M.t ∈ B ∧ M.t⁻¹ ∈ B ∧ M.y ∈ B :=
    ⟨(M.main_ty l h').1, M.yUnit_main_inverse l h h', (M.main_ty l h').2⟩
  have hVC (l : M.J) (h : M.V ≤ B) (h' : M.C l ≤ B) :
      M.t ∈ B ∧ M.t⁻¹ ∈ B ∧ M.y ∈ B :=
    ⟨(M.main_ty l h').1, h (mo363621_mem_coords₁ _ _ _ _), (M.main_ty l h').2⟩
  cases i with
  | root => exact hR hi
  | yUnit =>
    cases j with
    | root => exact hR hj
    | yUnit => exact (hij rfl).elim
    | inverse => exact hUV hi hj
    | marked j => exact hUC j hi hj
  | inverse =>
    cases j with
    | root => exact hR hj
    | yUnit => exact hUV hj hi
    | inverse => exact (hij rfl).elim
    | marked j => exact hVC j hi hj
  | marked i =>
    cases j with
    | root => exact hR hj
    | yUnit => exact hUC i hj hi
    | inverse => exact hVC i hj hi
    | marked j =>
      exact ⟨(M.main_ty i hi).1, M.main_main_inverse i j
        (fun h => hij (congrArg marked h)) hi hj, (M.main_ty i hi).2⟩

private theorem span (i j : mo363621_MarkIndex M.J) (hij : i ≠ j) (B : Subring F)
    (hi : M.charts i ≤ B) (hj : M.charts j ≤ B) :
    mo363621_localRing M.R ((M.rootElt i : F) * (M.rootElt j : F)) ≤ B := by
  obtain ⟨ht, hti, hy⟩ := M.pair_coords i j hij hi hj
  have h (l : mo363621_MarkIndex M.J) : (M.chartElt l : F)⁻¹ ∈ B := by
    cases l with
    | root => change (1 : F)⁻¹ ∈ B; simpa using B.one_mem
    | yUnit | marked => exact hti
    | inverse =>
      change (M.t⁻¹ * M.y⁻¹)⁻¹ ∈ B
      rw [M.inv_inverse]
      exact B.mul_mem hy ht
  have hi' := mo363621_localRing_le hi (h i)
  have hj' := mo363621_localRing_le hj (h j)
  rw [M.local_eq i] at hi'
  rw [M.local_eq j] at hj'
  apply mo363621_localRing_le ((mo363621_le_localRing _ _).trans hi')
  rw [mul_inv_rev]
  exact B.mul_mem (hj' (mo363621_localRing_inv_mem _ _)) (hi' (mo363621_localRing_inv_mem _ _))

private abbrev atlas : mo363621_SubringAtlas F :=
  ⟨mo363621_MarkIndex M.J, M.R, M.charts, M.rootElt, M.chartElt,
    M.root_ne, M.chart_ne, M.local_eq, M.span⟩

end mo363621_MarkedRings


private noncomputable def mo363621_scalarSpec {k F : Type u} [Field k] [Field F]
    (φ : k →+* F) (A : Subring F) (h : ∀ c, φ c ∈ A) :
    mo363621_specRing A ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (φ.codRestrict A h))

private theorem mo363621_scalarSpec_incl {k F : Type u} [Field k] [Field F]
    (φ : k →+* F) {A B : Subring F} (hA : ∀ c, φ c ∈ A) (hB : ∀ c, φ c ∈ B)
    (h : A ≤ B) :
    mo363621_specIncl h ≫ mo363621_scalarSpec φ A hA = mo363621_scalarSpec φ B hB := by
  rw [mo363621_scalarSpec, mo363621_specIncl, ← Spec.map_comp]
  rfl

private theorem mo363621_scalarSpec_probe {k F : Type u} [Field k] [Field F]
    (φ : k →+* F) (A : Subring F) (hA : ∀ c, φ c ∈ A) :
    mo363621_specProbe A ≫ mo363621_scalarSpec φ A hA =
      Spec.map (CommRingCat.ofHom φ) := by
  rw [mo363621_scalarSpec, mo363621_specProbe, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 1500000 in
private theorem mo363621_SubringAtlas.realize {k F : Type u} [Field k] [Field F]
    (A : mo363621_SubringAtlas F) [Nonempty A.J] (φ : k →+* F)
    (hR : ∀ c, φ c ∈ A.root) (hC : ∀ i c, φ c ∈ A.chart i)
    (hS : ∀ i, Smooth (mo363621_scalarSpec φ (A.chart i) (hC i))) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of k)) (p : Spec (CommRingCat.of F) ⟶ Y),
      Smooth g ∧ IsSeparated g ∧ p ≫ g = Spec.map (CommRingCat.ofHom φ) ∧
        Function.Injective p.appTop ∧
        Set.range (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
          {x | ∀ i, x ∈ A.chart i} := by
  classical
  let R := mo363621_scalarSpec φ A.root hR
  let m (i : A.J) := mo363621_scalarSpec φ (A.chart i) (hC i)
  have hc (i : A.J) :
      A.family.incl i ≫ m i = A.family.root i ≫ R := by
    change mo363621_specIncl (A.chart_le_piece i) ≫ mo363621_scalarSpec φ (A.chart i) (hC i) =
      mo363621_specIncl (A.root_le_piece i) ≫ mo363621_scalarSpec φ A.root hR
    rw [mo363621_scalarSpec_incl φ (hC i) (fun c => A.chart_le_piece i (hC i c)),
      mo363621_scalarSpec_incl φ hR (fun c => A.root_le_piece i (hR c))]
  have hm (i j : A.J) : A.glue.f i j ≫ m i = (A.glue.t i j ≫ A.glue.f j i) ≫ m j :=
    A.family.maps_compatible R m hc i j
  let g := mo363621_gluedMap A.glue m hm
  let U := A.glue.openCover
  letI : ∀ i, IsAffine (U.X i) := fun i =>
    inferInstanceAs (IsAffine (mo363621_specRing (A.chart i)))
  have hg (i : A.J) : A.glue.ι i ≫ g = m i :=
    mo363621_gluedMap_fac A.glue m hm i
  refine ⟨A.glue.glued, g, A.gluedProbe, ?_, ?_, ?_, A.probe_injective, A.probe_range⟩
  · apply mo363621_smooth_cover _ U
    intro i
    change Smooth (A.glue.ι i ≫ g)
    rw [hg i]
    exact hS i
  · letI : ∀ i : A.J, IsAffine (A.glue.U i) := fun i =>
      inferInstanceAs (IsAffine (mo363621_specRing (A.chart i)))
    exact mo363621_glue_separated A.glue g (A.pair_closed g)
  · let i : A.J := Classical.choice inferInstance
    change (mo363621_specProbe (A.chart i) ≫ A.glue.ι i) ≫ g = _
    rw [Category.assoc, hg i]
    exact mo363621_scalarSpec_probe φ (A.chart i) (hC i)

private theorem mo363621_equiv_of_range {k : Type u} [Field k]
    {X Y T : Scheme.{u}} (p : T ⟶ X) (q : T ⟶ Y)
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k))
    (hf : p ≫ f = q ≫ g)
    (hp : Function.Injective p.appTop) (hq : Function.Injective q.appTop)
    (hr : Set.range p.appTop = Set.range q.appTop) :
    letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
    letI : Algebra k Γ(Y, ⊤) := (globalSectionsRingHom g).toAlgebra
    Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(Y, ⊤)) := by
  letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
  letI : Algebra k Γ(Y, ⊤) := (globalSectionsRingHom g).toAlgebra
  let B := q.appTop.hom.range
  have hpB (x : Γ(X, ⊤)) : p.appTop x ∈ B := by
    change p.appTop x ∈ Set.range q.appTop
    rw [← hr]
    exact ⟨x, rfl⟩
  let pB := p.appTop.hom.codRestrict B hpB
  let qB := q.appTop.hom.codRestrict B (fun y => ⟨y, rfl⟩)
  have ep : Function.Bijective pB := by
    constructor
    · exact fun a b h => hp (congrArg (fun x : B => (x : Γ(T, ⊤))) h)
    · intro b
      have hb : (b : Γ(T, ⊤)) ∈ Set.range q.appTop := b.property
      rw [← hr] at hb
      obtain ⟨a, ha⟩ := hb
      exact ⟨a, Subtype.ext ha⟩
  have eq : Function.Bijective qB := by
    constructor
    · exact fun a b h => hq (congrArg (fun x : B => (x : Γ(T, ⊤))) h)
    · rintro ⟨b, c, rfl⟩
      exact ⟨c, rfl⟩
  let e1 := RingEquiv.ofBijective pB ep
  let e2 := RingEquiv.ofBijective qB eq
  refine ⟨AlgEquiv.ofRingEquiv (f := e1.trans e2.symm) fun c => ?_⟩
  apply hq
  have h (a : Γ(X, ⊤)) : q.appTop (e2.symm (e1 a)) = p.appTop a :=
    congrArg (fun x : B => (x : Γ(T, ⊤))) (e2.apply_symm_apply (e1 a))
  change q.appTop (e2.symm (e1 (globalSectionsRingHom f c))) =
    q.appTop (globalSectionsRingHom g c)
  rw [h]
  simp only [globalSectionsRingHom, RingHom.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, hf]


namespace mo363621_MarkedRings
open mo363621_MarkIndex
variable {k F : Type u} [Field k] [Field F] (M : mo363621_MarkedRings k F)

private theorem scalars (i : mo363621_MarkIndex M.J) (x : k) : M.scalar x ∈ M.charts i := by
  cases i with
  | root => exact mo363621_le_coords _ _ _ _ (M.kA x)
  | yUnit => exact mo363621_le_coords _ _ _ _ (M.kA x)
  | inverse => exact mo363621_le_coords _ _ _ _ (M.kA x)
  | marked i => exact mo363621_le_coords _ _ _ _ (M.kB i x)

private theorem intersection
    (hanchors : ∀ x, x ∈ M.R → x ∈ M.U → x ∈ M.V → x ∈ M.A)
    (hconst : ∀ i x, x ∈ M.A → x ∈ M.C i → x ∈ M.B i) :
    {x | ∀ i, x ∈ M.charts i} = {x | x ∈ M.A ∧ ∀ i, x ∈ M.B i} := by
  ext x
  constructor
  · intro hx
    have ha := hanchors x (hx root) (hx yUnit) (hx inverse)
    exact ⟨ha, fun i => hconst i x ha (hx (marked i))⟩
  · rintro ⟨ha, hb⟩ i
    cases i with
    | root => exact mo363621_le_coords _ _ _ _ ha
    | yUnit => exact mo363621_le_coords _ _ _ _ ha
    | inverse => exact mo363621_le_coords _ _ _ _ ha
    | marked i => exact mo363621_le_coords _ _ _ _ (hb i)

end mo363621_MarkedRings

private structure mo363621_GlueInput {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) where
  F : Type u
  [fieldF : Field F]
  M : mo363621_MarkedRings k F
  probe : Spec (CommRingCat.of F) ⟶ X
  probe_fac : probe ≫ f = Spec.map (CommRingCat.ofHom M.scalar)
  probe_inj : Function.Injective probe.appTop
  probe_range :
    Set.range (probe.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
      {x | x ∈ M.A ∧ ∀ i, x ∈ M.B i}
  anchorConstants : ∀ x, x ∈ M.R → x ∈ M.U → x ∈ M.V → x ∈ M.A
  chartConstants : ∀ i x, x ∈ M.A → x ∈ M.C i → x ∈ M.B i
  chartSmooth : ∀ i, Smooth (mo363621_scalarSpec M.scalar (M.charts i) (M.scalars i))

private theorem mo363621_of_glueInput {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (A : mo363621_GlueInput f) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of k)), Smooth g ∧ IsSeparated g ∧
      (letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
       letI : Algebra k Γ(Y, ⊤) := (globalSectionsRingHom g).toAlgebra
       Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(Y, ⊤))) := by
  letI := A.fieldF
  letI : Nonempty A.M.atlas.J := ⟨mo363621_MarkIndex.root⟩
  obtain ⟨Y, g, q, hsm, hsep, hfac, hi, hr⟩ := A.M.atlas.realize A.M.scalar
    (fun c => mo363621_le_coords _ _ _ _ (A.M.kA c)) A.M.scalars A.chartSmooth
  change Set.range (q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A.F)).hom) =
    {x | ∀ i, x ∈ A.M.charts i} at hr
  rw [A.M.intersection A.anchorConstants A.chartConstants, ← A.probe_range] at hr
  let e := Scheme.ΓSpecIso (CommRingCat.of A.F)
  have he {Z : Scheme.{u}} (r : Spec (CommRingCat.of A.F) ⟶ Z)
      (x : Γ(Spec (CommRingCat.of A.F), ⊤)) :
      e.hom x ∈ Set.range (r.appTop ≫ e.hom) ↔ x ∈ Set.range r.appTop := by
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, e.commRingCatIsoToRingEquiv.injective hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
  have hr' : Set.range A.probe.appTop = Set.range q.appTop := by
    ext x
    rw [← he A.probe x, ← he q x, hr]
  exact ⟨Y, g, hsm, hsep, mo363621_equiv_of_range A.probe q f g
    (A.probe_fac.trans hfac.symm) A.probe_inj hi hr'⟩


private theorem mo363621_generic_mem (X : Scheme.{u}) [IrreducibleSpace X]
    (U : X.Opens) [Nonempty U] : genericPoint X ∈ U := by
  obtain ⟨x⟩ : Nonempty U := inferInstance
  apply (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
  exact ⟨x.val, Set.mem_univ _, x.property⟩

private theorem mo363621_common_principal {X : Scheme.{u}}
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V) :
    ∃ a : Γ(X, U), ∃ b : Γ(X, V), x ∈ X.basicOpen a ∧ X.basicOpen a = X.basicOpen b := by
  have basis {A W : X.Opens} (hA : IsAffineOpen A) (hle : W ≤ A) (hW : x ∈ W) :
      ∃ s : Γ(X, A), x ∈ X.basicOpen s ∧ X.basicOpen s ≤ W := by
    obtain ⟨b, hb, hbx⟩ := hA.exists_basicOpen_le (⟨x, hW⟩ : W) (hle hW)
    exact ⟨b, hbx, hb⟩
  obtain ⟨b, hb, hbsub⟩ := basis hV (W := U ⊓ V) inf_le_right ⟨hxU, hxV⟩
  let W := X.basicOpen b
  have hWU : W ≤ U := hbsub.trans inf_le_left
  obtain ⟨a, ha, hasub⟩ := basis hU hWU hb
  let r : Γ(X, U) ⟶ Γ(X, W) := X.presheaf.map (homOfLE hWU).op
  let rV : Γ(X, V) ⟶ Γ(X, W) := X.presheaf.map (homOfLE (X.basicOpen_le b)).op
  letI : Algebra Γ(X, V) Γ(X, W) := rV.hom.toAlgebra
  haveI : IsLocalization.Away b Γ(X, W) := hV.isLocalization_basicOpen b
  obtain ⟨⟨c, d⟩, h⟩ := IsLocalization.surj (Submonoid.powers b) (r a)
  obtain ⟨n, hn⟩ := d.property
  have he : r a * (rV b) ^ n = rV c := by
    change r a * rV (d : Γ(X, V)) = rV c at h
    rw [← hn, map_pow] at h
    exact h
  have hbW : X.basicOpen (rV b) = W := by
    change X.basicOpen ((X.presheaf.map (homOfLE (X.basicOpen_le b)).op) b) = W
    rw [X.basicOpen_res]
    exact inf_idem _
  have hbN : X.basicOpen ((rV b) ^ n) = W := by
    by_cases hn0 : n = 0
    · rw [hn0, pow_zero, X.basicOpen_one]
    · rw [X.basicOpen_pow _ (Nat.pos_of_ne_zero hn0), hbW]
  refine ⟨a, c * b, ha, ?_⟩
  calc
    X.basicOpen a = X.basicOpen (r a) := by
      change _ = X.basicOpen ((X.presheaf.map (homOfLE hWU).op) a)
      rw [X.basicOpen_res, inf_eq_right.mpr hasub]
    _ = X.basicOpen (r a * (rV b) ^ n) := by
      rw [X.basicOpen_mul, hbN, inf_eq_left.mpr (X.basicOpen_le _)]
    _ = X.basicOpen (rV c) := by rw [he]
    _ = X.basicOpen (c * b) := by
      change X.basicOpen ((X.presheaf.map (homOfLE (X.basicOpen_le b)).op) c) = _
      rw [X.basicOpen_res, X.basicOpen_mul, inf_comm]


private theorem mo363621_functionField_restrict (X : Scheme.{u}) [IrreducibleSpace X]
    {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) :
    X.presheaf.map (homOfLE h).op ≫ X.germToFunctionField V = X.germToFunctionField U := by
  change X.presheaf.map (homOfLE h).op ≫ X.presheaf.germ V (genericPoint X) _ =
    X.presheaf.germ U (genericPoint X) _
  exact X.presheaf.germ_res _ _ _

private theorem mo363621_basicOpen_germ_range (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (s : Γ(X, U)) [Nonempty (X.basicOpen s)] :
    (X.germToFunctionField (X.basicOpen s)).hom.range =
      mo363621_localRing (X.germToFunctionField U).hom.range (X.germToFunctionField U s) := by
  let W := X.basicOpen s
  let r : Γ(X, U) ⟶ Γ(X, W) := X.presheaf.map (homOfLE (X.basicOpen_le s)).op
  let gu := X.germToFunctionField U
  let gw := X.germToFunctionField W
  letI : Algebra Γ(X, U) Γ(X, W) := r.hom.toAlgebra
  haveI : IsLocalization.Away s Γ(X, W) := hU.isLocalization_basicOpen s
  have hgr : ∀ a, gw (r a) = gu a := by
    intro a
    exact congrArg (fun m => m a) (mo363621_functionField_restrict X (X.basicOpen_le s))
  have hs : gu s ≠ 0 := by
    intro he
    have hz : s = 0 := (X.germToFunctionField_injective U) (he.trans gu.hom.map_zero.symm)
    have hne : Nonempty (X.basicOpen s) := inferInstance
    rw [hz, X.basicOpen_zero] at hne
    obtain ⟨x⟩ := hne
    exact x.property
  have hl := mo363621_le_localRing gu.hom.range (gu s)
  have hi := mo363621_localRing_inv_mem gu.hom.range (gu s)
  apply le_antisymm
  · rintro b ⟨c, rfl⟩
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) c
    obtain ⟨n, hn⟩ := d.property
    have ha : gw c * (gu s) ^ n = gu a := by
      change c * r (d : Γ(X, U)) = r a at h
      rw [← hn] at h
      simpa only [map_mul, map_pow, hgr] using congrArg (fun v => gw v) h
    have he : gw c = gu a * (gu s)⁻¹ ^ n := by
      rw [← ha, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
    rw [he]
    exact (mo363621_localRing gu.hom.range (gu s)).mul_mem (hl ⟨a, rfl⟩)
      ((mo363621_localRing gu.hom.range (gu s)).pow_mem hi _)
  · apply mo363621_localRing_le
    · rintro b ⟨a, rfl⟩
      exact ⟨r a, hgr _⟩
    · let c : Γ(X, W) := IsLocalization.Away.invSelf (S := Γ(X, W)) s
      refine ⟨c, ?_⟩
      have hh : gu s * gw c = 1 := by
        have h : r s * c = 1 := IsLocalization.Away.mul_invSelf (S := Γ(X, W)) s
        simpa only [map_mul, map_one, hgr] using congrArg (fun v : Γ(X, W) => gw v) h
      apply mul_left_cancel₀ hs
      rw [hh, mul_inv_cancel₀ hs]


private theorem mo363621_basicOpen_germ_ne (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U] (s : Γ(X, U)) [Nonempty (X.basicOpen s)] :
    X.germToFunctionField U s ≠ 0 := by
  intro he
  have hz : s = 0 := (X.germToFunctionField_injective U)
    (he.trans (X.germToFunctionField U).hom.map_zero.symm)
  have hne : Nonempty (X.basicOpen s) := inferInstance
  rw [hz, X.basicOpen_zero] at hne
  obtain ⟨x⟩ := hne
  exact x.property

private theorem mo363621_germRange_congr (X : Scheme.{u}) [IrreducibleSpace X]
    {U V : X.Opens} [Nonempty U] [Nonempty V] (e : U = V) :
    (X.germToFunctionField U).hom.range = (X.germToFunctionField V).hom.range := by
  subst V
  rfl

private theorem mo363621_common_functionField_localizations (X : Scheme.{u})
    [AlgebraicGeometry.IsIntegral X] {U V : X.Opens} [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ (a : (X.germToFunctionField U).hom.range) (b : (X.germToFunctionField V).hom.range),
      (a : X.functionField) ≠ 0 ∧ (b : X.functionField) ≠ 0 ∧
        mo363621_localRing (X.germToFunctionField U).hom.range (a : X.functionField) =
          mo363621_localRing (X.germToFunctionField V).hom.range (b : X.functionField) := by
  obtain ⟨a, b, hab, e⟩ :=
    mo363621_common_principal hU hV (mo363621_generic_mem X U) (mo363621_generic_mem X V)
  letI : Nonempty (X.basicOpen a) := ⟨⟨genericPoint X, hab⟩⟩
  letI : Nonempty (X.basicOpen b) := e ▸ (inferInstance : Nonempty (X.basicOpen a))
  refine ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, mo363621_basicOpen_germ_ne X a,
    mo363621_basicOpen_germ_ne X b, ?_⟩
  rw [← mo363621_basicOpen_germ_range X hU a, ← mo363621_basicOpen_germ_range X hV b]
  exact mo363621_germRange_congr X e


private theorem mo363621_cardinal_labels {k K J : Type u} [Field k] [Field K]
    (φ : k →+* K) (A : J → Subring K) (hinj : Function.Injective A)
    (hfin : ∀ i, ∃ s : List K, A i =
      Subring.closure ((φ.range : Set K) ∪ {x | x ∈ s}))
    (hK : Cardinal.mk K ≤ Cardinal.mk (k × ℕ)) :
    Nonempty (J ↪ k × ℕ) := by
  classical
  choose L hL using hfin
  have hLinj : Function.Injective L := by
    intro i j h
    apply hinj
    rw [hL i, hL j, h]
  have hnat : Cardinal.aleph0 ≤ Cardinal.mk (k × ℕ) := by
    have h : Cardinal.mk (ULift.{u} ℕ) ≤ Cardinal.mk (k × ℕ) :=
      Cardinal.mk_le_of_injective
        (f := fun n : ULift.{u} ℕ => ((0 : k), n.down))
        (fun a b hab => ULift.ext _ _ (congrArg Prod.snd hab))
    simpa using h
  apply (Cardinal.le_def _ _).mp
  calc
    Cardinal.mk J ≤ Cardinal.mk (List K) := Cardinal.mk_le_of_injective hLinj
    _ ≤ max Cardinal.aleph0 (Cardinal.mk K) := Cardinal.mk_list_le_max K
    _ ≤ Cardinal.mk (k × ℕ) := max_le hnat hK


private theorem mo363621_eval_poly_mem {R F : Type u} [CommRing R] [Field F]
    (B : Subring F) (f : R →+* F) (hf : ∀ a, f a ∈ B) {x : F} (hx : x ∈ B)
    (p : Polynomial R) : Polynomial.eval₂RingHom f x p ∈ B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using B.add_mem hp hq
  | monomial n a =>
    simpa [← Polynomial.C_mul_X_pow_eq_monomial] using B.mul_mem (hf a) (B.pow_mem hx n)

private theorem mo363621_eval_laurent_mem {R F : Type u} [CommRing R] [Field F]
    (B : Subring F) (f : R →+* F) (hf : ∀ a, f a ∈ B) {x : F} (hx : x ≠ 0)
    (hB : x ∈ B) (hBi : x⁻¹ ∈ B)
    (p : LaurentPolynomial R) :
    LaurentPolynomial.eval₂ f (Units.mk0 x hx) p ∈ B := by
  induction p using LaurentPolynomial.induction_on with
  | h_C a => simpa only [LaurentPolynomial.eval₂_C] using hf a
  | h_add hp hq => simpa only [map_add] using B.add_mem hp hq
  | h_C_mul_T n a ih =>
    rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact B.mul_mem ih (by simpa only [LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_mk0] using hB)
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact B.mul_mem ih (by simpa only [LaurentPolynomial.eval₂_T, zpow_neg,
      zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0] using hBi)

private noncomputable def mo363621_main_eval {F : Type u} [Field F] (B : Subring F)
    (x y : F) (hy : y ≠ 0) : LaurentPolynomial (Polynomial B) →+* F :=
  LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom B.subtype x) (Units.mk0 y hy)

private theorem mo363621_main_eval_range {F : Type u} [Field F] (B : Subring F)
    (x y : F) (hy : y ≠ 0) : (RingHom.range (R := LaurentPolynomial (Polynomial B)) (mo363621_main_eval B x y hy)) =
      mo363621_coords B x y y⁻¹ := by
  apply le_antisymm
  · rintro a ⟨p, rfl⟩
    exact mo363621_eval_laurent_mem _ _ (fun h => mo363621_eval_poly_mem _ _
      (fun b => mo363621_le_coords _ _ _ _ b.property) (mo363621_mem_coords₁ _ _ _ _) h)
      hy (mo363621_mem_coords₂ _ _ _ _) (mo363621_mem_coords₃ _ _ _ _) p
  · apply mo363621_coords_le
    · intro a ha
      refine ⟨LaurentPolynomial.C (Polynomial.C ⟨a, ha⟩), ?_⟩
      simp [mo363621_main_eval, LaurentPolynomial.eval₂_C]
    · refine ⟨LaurentPolynomial.C Polynomial.X, ?_⟩
      simp [mo363621_main_eval, LaurentPolynomial.eval₂_C]
    · refine ⟨LaurentPolynomial.T 1, ?_⟩
      simp [mo363621_main_eval, LaurentPolynomial.eval₂_T]
    · refine ⟨LaurentPolynomial.T (-1), ?_⟩
      simp [mo363621_main_eval, LaurentPolynomial.eval₂_T, Units.val_inv_eq_inv_val]

private noncomputable def mo363621_root_eval {F : Type u} [Field F] (B : Subring F)
    (x y : F) (hx : x ≠ 0) : Polynomial (LaurentPolynomial B) →+* F :=
  Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ B.subtype (Units.mk0 x hx)) y

private theorem mo363621_root_eval_range {F : Type u} [Field F] (B : Subring F)
    (x y : F) (hx : x ≠ 0) : (RingHom.range (R := Polynomial (LaurentPolynomial B)) (mo363621_root_eval B x y hx)) =
      mo363621_coords B x x⁻¹ y := by
  apply le_antisymm
  · rintro a ⟨p, rfl⟩
    exact mo363621_eval_poly_mem _ _ (fun h => mo363621_eval_laurent_mem _ _
      (fun b => mo363621_le_coords _ _ _ _ b.property) hx
      (mo363621_mem_coords₁ _ _ _ _) (mo363621_mem_coords₂ _ _ _ _) h)
      (mo363621_mem_coords₃ _ _ _ _) p
  · apply mo363621_coords_le
    · intro a ha
      refine ⟨Polynomial.C (LaurentPolynomial.C ⟨a, ha⟩), ?_⟩
      simp [mo363621_root_eval, LaurentPolynomial.eval₂_C]
    · refine ⟨Polynomial.C (LaurentPolynomial.T 1), ?_⟩
      simp [mo363621_root_eval, LaurentPolynomial.eval₂_T]
    · refine ⟨Polynomial.C (LaurentPolynomial.T (-1)), ?_⟩
      simp [mo363621_root_eval, LaurentPolynomial.eval₂_T, Units.val_inv_eq_inv_val]
    · refine ⟨Polynomial.X, ?_⟩
      simp [mo363621_root_eval]

private noncomputable def mo363621_inverse_eval {F : Type u} [Field F] (B : Subring F)
    (x y : F) : Polynomial (Polynomial B) →+* F :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom B.subtype x) y

private theorem mo363621_inverse_eval_range {F : Type u} [Field F] (B : Subring F)
    (x y : F) : (RingHom.range (R := Polynomial (Polynomial B)) (mo363621_inverse_eval B x y)) = mo363621_coords B x y 0 := by
  apply le_antisymm
  · rintro a ⟨p, rfl⟩
    exact mo363621_eval_poly_mem _ _ (fun h => mo363621_eval_poly_mem _ _
      (fun b => mo363621_le_coords _ _ _ _ b.property) (mo363621_mem_coords₁ _ _ _ _) h)
      (mo363621_mem_coords₂ _ _ _ _) p
  · apply mo363621_coords_le
    · intro a ha
      refine ⟨Polynomial.C (Polynomial.C ⟨a, ha⟩), ?_⟩
      simp [mo363621_inverse_eval]
    · refine ⟨Polynomial.C Polynomial.X, ?_⟩
      simp [mo363621_inverse_eval]
    · refine ⟨Polynomial.X, ?_⟩
      simp [mo363621_inverse_eval]
    · exact (RingHom.range (R := Polynomial (Polynomial B)) (mo363621_inverse_eval B x y)).zero_mem

private theorem mo363621_poly_smooth (R : Type u) [CommRing R] :
    (Polynomial.C : R →+* Polynomial R).Smooth := by
  apply RingHom.smooth_algebraMap.mpr
  constructor
  · first | exact Algebra.FormallySmooth.polynomial | infer_instance
  · infer_instance

private theorem mo363621_laurent_smooth (R : Type u) [CommRing R] :
    (LaurentPolynomial.C : R →+* LaurentPolynomial R).Smooth := by
  have h : (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R).Smooth := by
    change (algebraMap (Polynomial R) (LaurentPolynomial R)).Smooth
    exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away Polynomial.X)
  have he : (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R).comp Polynomial.C =
      LaurentPolynomial.C := by
    apply RingHom.ext
    exact Polynomial.toLaurent_C
  rw [← he]
  exact (mo363621_poly_smooth R).comp h

private theorem mo363621_poly_linear_injective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (c : Sˣ) (d : S) :
    Function.Injective (Polynomial.eval₂RingHom (Polynomial.C.comp f)
      (Polynomial.C (c : S) * Polynomial.X + Polynomial.C d)) := by
  let eval := Polynomial.eval₂RingHom (Polynomial.C : S →+* Polynomial S)
    (Polynomial.C (c : S) * Polynomial.X + Polynomial.C d)
  let inv := Polynomial.eval₂RingHom (Polynomial.C : S →+* Polynomial S)
    (Polynomial.C (↑(c⁻¹) : S) * (Polynomial.X - Polynomial.C d))
  have he : inv.comp eval = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [inv, eval]
    · have h : Polynomial.C (c : S) * Polynomial.C (↑(c⁻¹) : S) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      change inv (eval Polynomial.X) = Polynomial.X
      have heval : eval Polynomial.X = Polynomial.C (c : S) * Polynomial.X + Polynomial.C d := by
        simp [eval]
      have hInvX : inv Polynomial.X = Polynomial.C (↑(c⁻¹) : S) * (Polynomial.X - Polynomial.C d) := by
        simp [inv]
      have hInvC (a : S) : inv (Polynomial.C a) = Polynomial.C a := by
        simp [inv]
      rw [heval, map_add, map_mul, hInvX, hInvC, hInvC, ← mul_assoc, h, one_mul, sub_add_cancel]

  have hi : Function.Injective eval := by
    apply Function.LeftInverse.injective (g := inv)
    intro a
    exact congrArg (fun m : Polynomial S →+* Polynomial S => m a) he
  have hcomp : Polynomial.eval₂RingHom (Polynomial.C.comp f)
      (Polynomial.C (c : S) * Polynomial.X + Polynomial.C d) =
        eval.comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext <;> simp [eval]
  rw [hcomp]
  exact hi.comp (Polynomial.map_injective _ hf)

private theorem mo363621_laurent_injective {R F : Type u} [CommRing R] [IsDomain R]
    [Field F] (f : LaurentPolynomial R →+* F)
    (hf : Function.Injective (f.comp Polynomial.toLaurent)) : Function.Injective f := by
  intro x y he
  apply sub_eq_zero.mp
  let z := x - y
  have hz : f z = 0 := by dsimp [z]; rw [map_sub, he, sub_self]
  obtain ⟨⟨p, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z
  have hp : p = 0 := by
    apply hf
    change f (algebraMap (Polynomial R) (LaurentPolynomial R) p) = f (algebraMap _ _ 0)
    rw [← h, map_mul, hz, zero_mul, map_zero, map_zero]
  have hs : IsUnit (algebraMap (Polynomial R) (LaurentPolynomial R) (s : Polynomial R)) :=
    IsLocalization.map_units _ s
  rw [hp, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsUnit.ne_zero hs)

private abbrev mo363621_L {K : Type u} [Field K] := LaurentPolynomial K
private abbrev mo363621_LL (K : Type u) [Field K] :=
  LaurentPolynomial (LaurentPolynomial K)
private abbrev mo363621_F (K : Type u) [Field K] := FractionRing (mo363621_LL K)

private noncomputable def mo363621_Tunit (R : Type u) [CommRing R] : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private noncomputable abbrev mo363621_laurentFrac (K : Type u) [Field K] :
    mo363621_LL K →+* mo363621_F K := algebraMap _ _

private noncomputable abbrev mo363621_Fcoeff (K : Type u) [Field K] :
    K →+* mo363621_F K :=
  (mo363621_laurentFrac K).comp (LaurentPolynomial.C.comp LaurentPolynomial.C)

private noncomputable abbrev mo363621_Ft (K : Type u) [Field K] : mo363621_F K :=
  mo363621_laurentFrac K (LaurentPolynomial.C (LaurentPolynomial.T 1))

private noncomputable abbrev mo363621_Fy (K : Type u) [Field K] : mo363621_F K :=
  mo363621_laurentFrac K (LaurentPolynomial.T 1)

private theorem mo363621_Ft_ne (K : Type u) [Field K] : mo363621_Ft K ≠ 0 :=
  ((mo363621_Tunit K).isUnit.map ((mo363621_laurentFrac K).comp LaurentPolynomial.C)).ne_zero

private theorem mo363621_Fy_sub_ne (K : Type u) [Field K] (a : K) :
    mo363621_Fy K - mo363621_Fcoeff K a * mo363621_Ft K ≠ 0 := by
  intro he
  have hi := (IsFractionRing.injective (mo363621_LL K) (mo363621_F K)).comp
    (Polynomial.toLaurent_injective (R := LaurentPolynomial K))
  have hz : (Polynomial.X : Polynomial (LaurentPolynomial K)) -
      Polynomial.C (LaurentPolynomial.C a * LaurentPolynomial.T 1) = 0 := by
    apply hi
    change mo363621_laurentFrac K (Polynomial.toLaurent (_ - _)) =
      mo363621_laurentFrac K (Polynomial.toLaurent 0)
    simpa only [map_sub, map_mul, map_zero, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      RingHom.comp_apply] using he
  have hh := congrArg (fun p : Polynomial (LaurentPolynomial K) => p.coeff 1) hz
  simpa [Polynomial.coeff_sub, Polynomial.coeff_X] using hh

private noncomputable def mo363621_linearInner {K : Type u} [Field K] (g : K) :
    Polynomial K →+* LaurentPolynomial K :=
  Polynomial.toLaurent.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C g⁻¹ * Polynomial.X))

private theorem mo363621_linearInner_inj {K : Type u} [Field K] {g : K} (hg : g ≠ 0) :
    Function.Injective (mo363621_linearInner g) := by
  apply Polynomial.toLaurent_injective.comp
  simpa only [Units.val_mk0, Polynomial.C_0, add_zero, RingHom.comp_id] using
    mo363621_poly_linear_injective (RingHom.id K) Function.injective_id
      (Units.mk0 g⁻¹ (inv_ne_zero hg)) 0

private theorem mo363621_markerEval_inj {K : Type u} [Field K]
    (g a : K) (n : ℕ) (hg : g ≠ 0) :
    let e := mo363621_Fcoeff K
    let t := mo363621_Ft K
    let y := mo363621_Fy K
    let v := mo363621_v t y (e a) n
    ∀ hv : v ≠ 0,
    Function.Injective (LaurentPolynomial.eval₂
      (Polynomial.eval₂RingHom e (mo363621_u t (e g))) (Units.mk0 v hv)) := by
  intro e t y v hv
  let L := LaurentPolynomial K
  let c : Lˣ := (mo363621_Tunit K)⁻¹ ^ (n + 2)
  let d : L := -(LaurentPolynomial.C a * LaurentPolynomial.T 1) * (c : L)
  let q := mo363621_linearInner g
  let P := Polynomial.eval₂RingHom (Polynomial.C.comp q)
    (Polynomial.C (c : L) * Polynomial.X + Polynomial.C d)
  let m := (mo363621_laurentFrac K).comp Polynomial.toLaurent
  let u := mo363621_u t (e g)
  let E := LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom e u) (Units.mk0 v hv)
  have hq : (mo363621_laurentFrac K).comp (LaurentPolynomial.C.comp q) =
      Polynomial.eval₂RingHom e u := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [q, mo363621_linearInner, e, Polynomial.toLaurent_C]
    · change mo363621_laurentFrac K (LaurentPolynomial.C (q Polynomial.X)) = _
      have hqX : q Polynomial.X = LaurentPolynomial.C g⁻¹ * LaurentPolynomial.T 1 := by
        simp [q, mo363621_linearInner, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      rw [hqX, map_mul, map_mul]
      change e g⁻¹ * t = Polynomial.eval₂RingHom e u Polynomial.X
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change e g⁻¹ * t = t * (e g)⁻¹
      rw [map_inv₀, mul_comm]
  have hC (z : L) : m (Polynomial.C z) = mo363621_laurentFrac K (LaurentPolynomial.C z) := by
    simp [m, Polynomial.toLaurent_C]
  let ρ := (mo363621_laurentFrac K).comp (LaurentPolynomial.C : L →+* mo363621_LL K)
  have hc : m (Polynomial.C (c : L)) = (t⁻¹) ^ (n + 2) := by
    rw [hC]
    change ρ (↑((mo363621_Tunit K)⁻¹) ^ (n + 2)) = (t⁻¹) ^ (n + 2)
    rw [map_pow]
    have h : ρ (↑((mo363621_Tunit K)⁻¹) : L) = t⁻¹ := by
      change ((Units.map ρ.toMonoidHom (mo363621_Tunit K))⁻¹ : (mo363621_F K)ˣ).val = _
      rw [Units.val_inv_eq_inv_val]
      rfl
    rw [h]
  have hV : m (Polynomial.C (c : L) * Polynomial.X + Polynomial.C d) = v := by
    rw [map_add, map_mul, hc, hC]
    have hX : m (Polynomial.X : Polynomial L) = y :=
      congrArg (mo363621_laurentFrac K) Polynomial.toLaurent_X
    rw [hX]
    change t⁻¹ ^ (n + 2) * y + ρ (-(LaurentPolynomial.C a * LaurentPolynomial.T 1) * (c : L)) = _
    have hc' : ρ (c : L) = t⁻¹ ^ (n + 2) := (hC _).symm.trans hc
    rw [map_mul, map_neg, map_mul, hc']
    change t⁻¹ ^ (n + 2) * y + -(e a * t) * (t⁻¹) ^ (n + 2) = _
    unfold v mo363621_v
    ring
  have he : E.comp Polynomial.toLaurent = m.comp P := by
    apply Polynomial.ringHom_ext
    · intro p
      change E (Polynomial.toLaurent (Polynomial.C p)) = m (P (Polynomial.C p))
      rw [Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C]
      have hP : P (Polynomial.C p) = Polynomial.C (q p) := by simp [P]
      rw [hP, hC]
      exact (DFunLike.congr_fun hq p).symm
    · simp only [RingHom.comp_apply, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_X,
        E, Units.val_mk0]
      simpa only [P, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hV.symm
  apply mo363621_laurent_injective _ 
  rw [he]
  exact ((IsFractionRing.injective (mo363621_LL K) (mo363621_F K)).comp
    Polynomial.toLaurent_injective).comp
      (mo363621_poly_linear_injective q (mo363621_linearInner_inj hg) c d)

private theorem mo363621_laurent_opposite {R : Type u} [CommRing R] [IsDomain R]
    (p q : Polynomial R)
    (h : Polynomial.toLaurent p = LaurentPolynomial.invert (Polynomial.toLaurent q)) :
    ∃ c : R, Polynomial.toLaurent p = LaurentPolynomial.C c := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  have he : p * Polynomial.X ^ q.natDegree = q.reverse := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, Polynomial.toLaurent_X_pow, h, LaurentPolynomial.toLaurent_reverse]
  have hdeg := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul hp (pow_ne_zero _ Polynomial.X_ne_zero),
    Polynomial.natDegree_X_pow] at hdeg
  have hr : q.reverse.natDegree ≤ q.natDegree := by
    change (Polynomial.reflect q.natDegree q).natDegree ≤ _
    simpa only [max_self] using (Polynomial.natDegree_reflect_le (N := q.natDegree) (p := q))
  have hzero : p.natDegree ≤ 0 := by omega
  refine ⟨p.coeff 0, ?_⟩
  have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hzero
  conv_lhs => rw [hp0]
  exact Polynomial.toLaurent_C _

private noncomputable def mo363621_pos (R : Type u) [CommRing R] : Subring (LaurentPolynomial R) :=
  Polynomial.toLaurent.range

private noncomputable def mo363621_neg (R : Type u) [CommRing R] : Subring (LaurentPolynomial R) :=
  (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent).range

private theorem mo363621_pos_neg {R : Type u} [CommRing R] [IsDomain R]
    {x : LaurentPolynomial R} (hp : x ∈ mo363621_pos R) (hn : x ∈ mo363621_neg R) :
    ∃ c : R, x = LaurentPolynomial.C c := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, hq⟩ := hn
  exact mo363621_laurent_opposite p q hq.symm

private theorem mo363621_Ft_inv (K : Type u) [Field K] :
    (mo363621_Ft K)⁻¹ =
      mo363621_laurentFrac K (LaurentPolynomial.C (LaurentPolynomial.T (-1))) := by
  apply mul_left_cancel₀ (mo363621_Ft_ne K)
  rw [mul_inv_cancel₀ (mo363621_Ft_ne K)]
  change 1 = mo363621_laurentFrac K (LaurentPolynomial.C (LaurentPolynomial.T 1)) * _
  rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
  simp

private theorem mo363621_Fy_ne (K : Type u) [Field K] : mo363621_Fy K ≠ 0 := by
  simpa only [map_zero, zero_mul, sub_zero] using mo363621_Fy_sub_ne K 0

private theorem mo363621_Fy_inv (K : Type u) [Field K] :
    (mo363621_Fy K)⁻¹ = mo363621_laurentFrac K (LaurentPolynomial.T (-1)) := by
  apply mul_left_cancel₀ (mo363621_Fy_ne K)
  rw [mul_inv_cancel₀ (mo363621_Fy_ne K)]
  change 1 = mo363621_laurentFrac K (LaurentPolynomial.T 1) * _
  rw [← map_mul, ← LaurentPolynomial.T_add]
  simp

private theorem mo363621_anchor_constant {K : Type u} [Field K] (A : Subring K)
    {x : mo363621_F K}
    (hR : x ∈ mo363621_coords (A.map (mo363621_Fcoeff K))
      (mo363621_Ft K) (mo363621_Ft K)⁻¹ (mo363621_Fy K))
    (hU : x ∈ mo363621_coords (A.map (mo363621_Fcoeff K))
      (mo363621_Ft K) (mo363621_Fy K) (mo363621_Fy K)⁻¹)
    (hV : x ∈ mo363621_coords (A.map (mo363621_Fcoeff K))
      (mo363621_Ft K)⁻¹ (mo363621_Fy K)⁻¹ 0) : x ∈ A.map (mo363621_Fcoeff K) := by
  let L := LaurentPolynomial K
  let φ := mo363621_laurentFrac K
  let γ := mo363621_Fcoeff K
  let t := mo363621_Ft K
  let y := mo363621_Fy K
  have hpC (p : L) : LaurentPolynomial.C p ∈ mo363621_pos L :=
    ⟨Polynomial.C p, Polynomial.toLaurent_C p⟩
  have hnC (p : L) : LaurentPolynomial.C p ∈ mo363621_neg L :=
    ⟨Polynomial.C p, by simp [mo363621_neg, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]⟩
  have hyP : y ∈ (mo363621_pos L).map φ :=
    ⟨LaurentPolynomial.T 1, ⟨Polynomial.X, Polynomial.toLaurent_X⟩, rfl⟩
  have hyN : y⁻¹ ∈ (mo363621_neg L).map φ := by
    change (mo363621_Fy K)⁻¹ ∈ _
    rw [mo363621_Fy_inv]
    exact ⟨_, ⟨Polynomial.X, by
      simp only [RingHom.comp_apply, Polynomial.toLaurent_X, RingEquiv.coe_toRingHom,
        AlgEquiv.toRingEquiv_toRingHom, LaurentPolynomial.invert_T]
      exact LaurentPolynomial.invert_T _⟩, rfl⟩
  have hRp : x ∈ (mo363621_pos L).map φ := by
    apply mo363621_coords_le _ _ _ hyP hR
    · rintro b ⟨a, ha, rfl⟩
      exact ⟨_, hpC (LaurentPolynomial.C a), rfl⟩
    · exact ⟨_, hpC (LaurentPolynomial.T 1), rfl⟩
    · rw [mo363621_Ft_inv]
      exact ⟨_, hpC (LaurentPolynomial.T (-1)), rfl⟩
  have hVn : x ∈ (mo363621_neg L).map φ := by
    apply mo363621_coords_le _ _ hyN (Subring.zero_mem _) hV
    · rintro b ⟨a, ha, rfl⟩
      exact ⟨_, hnC (LaurentPolynomial.C a), rfl⟩
    · rw [mo363621_Ft_inv]
      exact ⟨_, hnC (LaurentPolynomial.T (-1)), rfl⟩
  obtain ⟨p, hp, rfl⟩ := hRp
  obtain ⟨q, hq, heq⟩ := hVn
  have hqp : q = p := IsFractionRing.injective _ _ heq
  subst q
  obtain ⟨r, rfl⟩ := mo363621_pos_neg hp hq
  let eval := LaurentPolynomial.eval₂ (RingHom.id L) (1 : Lˣ)
  let N := (LaurentPolynomial.invert.toRingHom.comp
    (Polynomial.toLaurent.comp (Polynomial.mapRingHom A.subtype))).range
  have hcU : φ (LaurentPolynomial.C r) ∈ ((mo363621_pos K).comap eval).map φ := by
    apply mo363621_coords_le _ _ _ _ hU
    · rintro b ⟨a, ha, rfl⟩
      exact ⟨_, by
        change eval (LaurentPolynomial.C (LaurentPolynomial.C a)) ∈ mo363621_pos K
        simp only [eval, LaurentPolynomial.eval₂_C, RingHom.id_apply]
        exact ⟨Polynomial.C a, Polynomial.toLaurent_C a⟩, rfl⟩
    · exact ⟨_, by
        change eval (LaurentPolynomial.C (LaurentPolynomial.T 1)) ∈ mo363621_pos K
        simp only [eval, LaurentPolynomial.eval₂_C, RingHom.id_apply]
        exact ⟨Polynomial.X, Polynomial.toLaurent_X⟩, rfl⟩
    · exact ⟨LaurentPolynomial.T 1, by
        change eval (LaurentPolynomial.T 1) ∈ mo363621_pos K
        simpa [eval, LaurentPolynomial.eval₂_T] using (mo363621_pos K).one_mem, rfl⟩
    · rw [mo363621_Fy_inv]
      exact ⟨LaurentPolynomial.T (-1), by
        change eval (LaurentPolynomial.T (-1)) ∈ mo363621_pos K
        simpa [eval, LaurentPolynomial.eval₂_T] using (mo363621_pos K).one_mem, rfl⟩
  have hcV : φ (LaurentPolynomial.C r) ∈ (N.comap eval).map φ := by
    apply mo363621_coords_le _ _ _ (Subring.zero_mem _) hV
    · rintro b ⟨a, ha, rfl⟩
      exact ⟨_, by
        change eval (LaurentPolynomial.C (LaurentPolynomial.C a)) ∈ N
        simp only [eval, LaurentPolynomial.eval₂_C, RingHom.id_apply]
        refine ⟨Polynomial.C ⟨a, ha⟩, ?_⟩
        simp [Polynomial.toLaurent_C, LaurentPolynomial.invert_C], rfl⟩
    · rw [mo363621_Ft_inv]
      exact ⟨_, by
        change eval (LaurentPolynomial.C (LaurentPolynomial.T (-1))) ∈ N
        simp only [eval, LaurentPolynomial.eval₂_C, RingHom.id_apply]
        refine ⟨Polynomial.X, ?_⟩
        simp [Polynomial.toLaurent_X, LaurentPolynomial.invert_T], rfl⟩
    · rw [mo363621_Fy_inv]
      exact ⟨LaurentPolynomial.T (-1), by
        change eval (LaurentPolynomial.T (-1)) ∈ N
        simpa [eval, LaurentPolynomial.eval₂_T] using N.one_mem, rfl⟩
  have hr_of {B : Subring L} (h : φ (LaurentPolynomial.C r) ∈ (B.comap eval).map φ) :
      r ∈ B := by
    obtain ⟨p, hp, hp'⟩ := h
    have e : p = LaurentPolynomial.C r := IsFractionRing.injective _ _ hp'
    change eval p ∈ B at hp
    simpa only [e, eval, LaurentPolynomial.eval₂_C, RingHom.id_apply] using hp
  have hneg : N ≤ mo363621_neg K := by
    rintro a ⟨p, rfl⟩
    exact ⟨Polynomial.map A.subtype p, rfl⟩
  obtain ⟨c, hc⟩ := mo363621_pos_neg (hr_of hcU) (hneg (hr_of hcV))
  obtain ⟨p, hp⟩ := hr_of hcV
  have he : Polynomial.map A.subtype p = Polynomial.C c := by
    apply Polynomial.toLaurent_injective
    apply (LaurentPolynomial.invert (R := K)).injective
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C, ← hc]
    exact hp
  refine ⟨c, ?_, ?_⟩
  · have hh := congrArg (fun q : Polynomial K => q.coeff 0) he
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_zero, Subring.subtype_apply] at hh
    rw [← hh]
    exact (p.coeff 0).property
  · change γ c = φ (LaurentPolynomial.C r)
    rw [hc]
    rfl

private theorem mo363621_Fcoeff_inj (K : Type u) [Field K] :
    Function.Injective (mo363621_Fcoeff K) := (mo363621_Fcoeff K).injective

private noncomputable def mo363621_laurentMap {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (mo363621_Tunit S)

private theorem mo363621_laurentMap_toLaurent {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (mo363621_laurentMap f).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [mo363621_laurentMap, Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C]
  · simp [mo363621_laurentMap, Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T, mo363621_Tunit]

private theorem mo363621_laurentMap_inj {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (mo363621_laurentMap f) := by
  intro a b hab
  apply sub_eq_zero.mp
  let z := a - b
  have hz : mo363621_laurentMap f z = 0 := by
    change mo363621_laurentMap f (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨⟨p, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z
  have hp : p = 0 := by
    apply (Polynomial.toLaurent_injective (R := S)).comp (Polynomial.map_injective _ hf)
    change ((Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S).comp
      (Polynomial.mapRingHom f)) p = _ 
    rw [← mo363621_laurentMap_toLaurent]
    change mo363621_laurentMap f (algebraMap (Polynomial R) (LaurentPolynomial R) p) =
      Polynomial.toLaurent ((Polynomial.mapRingHom f) 0)
    rw [map_zero, map_zero]
    rw [← h, map_mul, hz, zero_mul]
  have hs : IsUnit (algebraMap (Polynomial R) (LaurentPolynomial R) (s : Polynomial R)) :=
    IsLocalization.map_units _ s
  rw [hp, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsUnit.ne_zero hs)

private theorem mo363621_laurentMap_eval {R S F : Type u} [CommRing R] [CommRing S]
    [CommRing F] (f : R →+* S) (g : S →+* F) (x : Fˣ) :
    (LaurentPolynomial.eval₂ g x).comp (mo363621_laurentMap f) =
      LaurentPolynomial.eval₂ (g.comp f) x := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  change ((LaurentPolynomial.eval₂ g x).comp (mo363621_laurentMap f)).comp
      Polynomial.toLaurent = (LaurentPolynomial.eval₂ (g.comp f) x).comp Polynomial.toLaurent
  rw [RingHom.comp_assoc, mo363621_laurentMap_toLaurent]
  apply Polynomial.ringHom_ext
  · intro a
    simp [Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C]
  · simp [Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T]

private theorem mo363621_evalPoly_map {R S F : Type u} [CommRing R] [CommRing S]
    [CommRing F] (f : R →+* S) (g : S →+* F) (x : F) :
    (Polynomial.eval₂RingHom g x).comp (Polynomial.mapRingHom f) =
      Polynomial.eval₂RingHom (g.comp f) x := by
  apply Polynomial.ringHom_ext <;> simp

private theorem mo363621_markerEval_restrict {K : Type u} [Field K] (B : Subring K)
    (g a : K) (n : ℕ) (hg : g ≠ 0) :
    let γ := mo363621_Fcoeff K
    let B' := B.map γ
    let t := mo363621_Ft K
    let y := mo363621_Fy K
    let u' := mo363621_u t (γ g)
    let v := mo363621_v t y (γ a) n
    ∀ hv : v ≠ 0,
    Function.Injective (mo363621_main_eval B' u' v hv) ∧
      ∀ x : K, γ x ∈ mo363621_coords B' u' v v⁻¹ → x ∈ B := by
  intro γ B' t y u' v hv
  let c : B' →+* K := B.subtype.comp (B.equivMapOfInjective γ γ.injective).symm.toRingHom
  have hγ : γ.comp c = B'.subtype := by
    ext b
    change γ ((B.equivMapOfInjective γ γ.injective).symm b : B) = (b : mo363621_F K)
    rw [← Subring.coe_equivMapOfInjective_apply B γ γ.injective, RingEquiv.apply_symm_apply]
  have hc : Function.Injective c :=
    Subtype.val_injective.comp (B.equivMapOfInjective γ γ.injective).symm.injective
  let η := mo363621_laurentMap (Polynomial.mapRingHom c)
  have hη : Function.Injective η :=
    mo363621_laurentMap_inj _ (Polynomial.map_injective c hc)
  let E := mo363621_main_eval B' u' v hv
  let G := LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom γ u') (Units.mk0 v hv)
  have hG : Function.Injective G := mo363621_markerEval_inj g a n hg hv
  have hEG : E = G.comp η := by
    change LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom B'.subtype u') _ = _
    rw [mo363621_laurentMap_eval, mo363621_evalPoly_map, hγ]
  refine ⟨?_, fun x hx => ?_⟩
  · change Function.Injective E
    rw [hEG]
    exact hG.comp hη
  · rw [← mo363621_main_eval_range B' u' v hv] at hx
    obtain ⟨p, hp⟩ := hx
    change E p = γ x at hp
    have hex : G (LaurentPolynomial.C (Polynomial.C x)) = γ x := by
      simp [G, LaurentPolynomial.eval₂_C]
    have hp' : η p = LaurentPolynomial.C (Polynomial.C x) :=
      hG ((congrArg (fun F : LaurentPolynomial (Polynomial B') →+* mo363621_F K => F p) hEG).symm.trans
        (hp.trans hex.symm))
    let evalR := (Polynomial.evalRingHom 0).comp
      (LaurentPolynomial.eval₂ (RingHom.id (Polynomial B')) 1)
    let evalS := (Polynomial.evalRingHom 0).comp
      (LaurentPolynomial.eval₂ (RingHom.id (Polynomial K)) 1)
    have hcomp : evalS.comp η = c.comp evalR := by
      dsimp [evalR, evalS, η]
      rw [RingHom.comp_assoc, mo363621_laurentMap_eval, ← RingHom.comp_assoc]
      have h := mo363621_laurentMap_eval (Polynomial.mapRingHom c)
        (RingHom.id (Polynomial K)) 1
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (Polynomial B')))
      change _ = _
      apply Polynomial.ringHom_ext
      · intro w
        simp [Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C, Polynomial.eval_map, Polynomial.coeff_zero_eq_eval_zero]
      · simp [Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T]
    have hh := congrArg (fun F : LaurentPolynomial (Polynomial B') →+* K => F p) hcomp
    change evalS (η p) = c (evalR p) at hh
    rw [hp'] at hh
    have hs : evalS (LaurentPolynomial.C (Polynomial.C x)) = x := by
      simp [evalS, LaurentPolynomial.eval₂_C]
    rw [hs] at hh
    rw [hh]
    exact ((B.equivMapOfInjective γ γ.injective).symm (evalR p)).property

private theorem mo363621_positivePoly_inj {K R : Type u} [Field K] [CommRing R]
    (map : R →+* LaurentPolynomial K) (hmap : Function.Injective map) :
    Function.Injective (Polynomial.eval₂RingHom
      ((mo363621_laurentFrac K).comp (LaurentPolynomial.C.comp map)) (mo363621_Fy K)) := by
  let L := LaurentPolynomial K
  let φ := mo363621_laurentFrac K
  let E := Polynomial.eval₂RingHom (φ.comp (LaurentPolynomial.C.comp map)) (mo363621_Fy K)
  have he : E = φ.comp ((Polynomial.toLaurent : Polynomial L →+* LaurentPolynomial L).comp
      (Polynomial.mapRingHom map)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [E, Polynomial.toLaurent_C]
    · simp [E, φ, mo363621_Fy, Polynomial.toLaurent_X]
  change Function.Injective E
  rw [he]
  exact ((IsFractionRing.injective (mo363621_LL K) (mo363621_F K)).comp Polynomial.toLaurent_injective).comp
    (Polynomial.map_injective _ hmap)

private theorem mo363621_negativePoly_inj {K R : Type u} [Field K] [CommRing R]
    (map : R →+* LaurentPolynomial K) (hmap : Function.Injective map) :
    Function.Injective (Polynomial.eval₂RingHom
      ((mo363621_laurentFrac K).comp (LaurentPolynomial.C.comp map)) (mo363621_Fy K)⁻¹) := by
  let L := LaurentPolynomial K
  let φ := mo363621_laurentFrac K
  let E := Polynomial.eval₂RingHom (φ.comp (LaurentPolynomial.C.comp map)) (mo363621_Fy K)⁻¹
  have he : E = φ.comp (LaurentPolynomial.invert.toRingHom.comp
      ((Polynomial.toLaurent : Polynomial L →+* LaurentPolynomial L).comp
      (Polynomial.mapRingHom map))) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [E, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    · simp [E, φ, mo363621_Fy_inv, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  change Function.Injective E
  rw [he]
  exact (((IsFractionRing.injective (mo363621_LL K) (mo363621_F K)).comp LaurentPolynomial.invert.injective).comp
    Polynomial.toLaurent_injective).comp (Polynomial.map_injective _ hmap)

private theorem mo363621_basicChartEvaluations {K : Type u} [Field K] (A : Subring K) :
    let γ := mo363621_Fcoeff K
    let A' := A.map γ
    let t := mo363621_Ft K
    let y := mo363621_Fy K
    Function.Injective (mo363621_root_eval A' t y (mo363621_Ft_ne K)) ∧
    Function.Injective (mo363621_main_eval A' t y (mo363621_Fy_ne K)) ∧
    Function.Injective (mo363621_inverse_eval A' t⁻¹ y⁻¹) := by
  intro γ A' t y
  let c : A' →+* K := A.subtype.comp (A.equivMapOfInjective γ γ.injective).symm.toRingHom
  have hγ : γ.comp c = A'.subtype := by
    ext a
    change γ ((A.equivMapOfInjective γ γ.injective).symm a : A) = (a : mo363621_F K)
    rw [← Subring.coe_equivMapOfInjective_apply A γ γ.injective, RingEquiv.apply_symm_apply]
  have hc : Function.Injective c :=
    Subtype.val_injective.comp (A.equivMapOfInjective γ γ.injective).symm.injective
  let C₁ := LaurentPolynomial.C.comp c
  let φ := mo363621_laurentFrac K
  let T := mo363621_Tunit K
  let F₁ := mo363621_laurentMap c
  let F₂ := (Polynomial.toLaurent : Polynomial K →+* LaurentPolynomial K).comp
    (Polynomial.mapRingHom c)
  let F₃ := LaurentPolynomial.invert.toRingHom.comp F₂
  have hF₁ : Function.Injective F₁ := mo363621_laurentMap_inj _ hc
  have hF₂ : Function.Injective F₂ := Polynomial.toLaurent_injective.comp
    (Polynomial.map_injective _ hc)
  have hF₃ : Function.Injective F₃ := LaurentPolynomial.invert.injective.comp hF₂
  let emb := φ.comp LaurentPolynomial.C
  have h₁ : emb.comp F₁ = LaurentPolynomial.eval₂ A'.subtype (Units.mk0 t (mo363621_Ft_ne K)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A'))
    change (emb.comp F₁).comp Polynomial.toLaurent =
      (LaurentPolynomial.eval₂ _ _).comp Polynomial.toLaurent
    have e : F₁.comp Polynomial.toLaurent = F₂ := mo363621_laurentMap_toLaurent c
    rw [RingHom.comp_assoc, e]
    apply Polynomial.ringHom_ext
    · intro a
      have h : _ = _ := DFunLike.congr_fun hγ a
      simpa [F₂, emb, φ, γ, Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C] using h
    · simp [F₂, emb, φ, t, mo363621_Ft, Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T]
  have h₂ : emb.comp F₂ = Polynomial.eval₂RingHom A'.subtype t := by
    apply Polynomial.ringHom_ext
    · intro a
      have hh := DFunLike.congr_fun hγ a
      simpa [F₂, emb, φ, γ, Polynomial.toLaurent_C] using hh
    · simp [F₂, emb, φ, t, mo363621_Ft, Polynomial.toLaurent_X]
  have h₃ : emb.comp F₃ = Polynomial.eval₂RingHom A'.subtype t⁻¹ := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [F₃, F₂, emb, φ, γ, Polynomial.toLaurent_C, LaurentPolynomial.invert_C] using
        (DFunLike.congr_fun hγ a)
    · simp [F₃, F₂, emb, φ, t, mo363621_Ft_inv, Polynomial.toLaurent_X,
        LaurentPolynomial.invert_T]
  refine ⟨?_, ?_, ?_⟩
  · unfold mo363621_root_eval
    rw [← h₁]
    exact mo363621_positivePoly_inj F₁ hF₁
  · unfold mo363621_main_eval
    rw [← h₂]
    apply mo363621_laurent_injective
    have h : (LaurentPolynomial.eval₂ (emb.comp F₂) (Units.mk0 y (mo363621_Fy_ne K))).comp
        Polynomial.toLaurent = Polynomial.eval₂RingHom (emb.comp F₂) y := by
      apply DFunLike.ext
      intro p
      exact LaurentPolynomial.eval₂_toLaurent _ _ _
    rw [h]
    exact mo363621_positivePoly_inj F₂ hF₂
  · unfold mo363621_inverse_eval
    rw [← h₃]
    exact mo363621_negativePoly_inj F₃ hF₃
private theorem mo363621_map_smooth {k K F : Type u} [Field k] [Field K] [Field F]
    (γ : K →+* F) (ψ : k →+* K) (A : Subring K) (hA : ∀ a, ψ a ∈ A)
    (hs : (ψ.codRestrict A hA).Smooth) (hAm : ∀ a, (γ.comp ψ) a ∈ A.map γ) :
    ((γ.comp ψ).codRestrict (A.map γ) hAm).Smooth := by
  let e := A.equivMapOfInjective γ γ.injective
  have he : e.toRingHom.comp (ψ.codRestrict A hA) = (γ.comp ψ).codRestrict (A.map γ) hAm := by
    ext a
    rfl
  rw [← he]
  exact RingHom.Smooth.respectsIso.1 _ e hs

private theorem mo363621_transfer_smooth {k R F : Type u} [Field k] [CommRing R] [Field F]
    (c : k →+* R) (hc : c.Smooth)
    (ψ : k →+* F) (ρ : R →+* F) (hi : Function.Injective ρ)
    (he : ρ.comp c = ψ) (A : Subring F) (hA : ρ.range = A) (hψ : ∀ a, ψ a ∈ A) :
    (ψ.codRestrict A hψ).Smooth := by
  let η : R →+* A := ρ.codRestrict A (fun r => hA ▸ (show ρ r ∈ ρ.range from ⟨r, rfl⟩))
  have hη : Function.Bijective η := by
    constructor
    · intro a b hab
      exact hi (congrArg (fun x : A => (x : F)) hab)
    · intro a
      have ha : (a : F) ∈ ρ.range := hA.symm ▸ a.property
      obtain ⟨r, hr⟩ := ha
      exact ⟨r, Subtype.ext hr⟩
  let e := RingEquiv.ofBijective η hη
  have hEq : ψ.codRestrict A hψ = e.toRingHom.comp c := by
    ext a
    exact (DFunLike.congr_fun he a).symm
  rw [hEq]
  exact RingHom.Smooth.respectsIso.1 _ e hc

private theorem mo363621_root_smooth {k F : Type u} [Field k] [Field F]
    (ψ : k →+* F) (A : Subring F) (ha : ∀ a, ψ a ∈ A) (hs : (ψ.codRestrict A ha).Smooth)
    (x y : F) (hx : x ≠ 0) (hi : Function.Injective (mo363621_root_eval A x y hx))
    (hB : ∀ a, ψ a ∈ mo363621_coords A x x⁻¹ y) :
    (ψ.codRestrict (mo363621_coords A x x⁻¹ y) hB).Smooth := by
  let c : k →+* A := ψ.codRestrict A ha
  have h :=
    hs.comp ((mo363621_laurent_smooth A).comp (mo363621_poly_smooth (LaurentPolynomial A)))
  refine mo363621_transfer_smooth _ h ψ (mo363621_root_eval A x y hx) hi ?_ _ (mo363621_root_eval_range _ _ _ _) hB
  ext a
  change mo363621_root_eval A x y hx (Polynomial.C (LaurentPolynomial.C (c a))) = ψ a
  simp [mo363621_root_eval, LaurentPolynomial.eval₂_C, c]

private theorem mo363621_main_smooth {k F : Type u} [Field k] [Field F]
    (ψ : k →+* F) (A : Subring F) (ha : ∀ a, ψ a ∈ A) (hs : (ψ.codRestrict A ha).Smooth)
    (x y : F) (hy : y ≠ 0) (hi : Function.Injective (mo363621_main_eval A x y hy))
    (hB : ∀ a, ψ a ∈ mo363621_coords A x y y⁻¹) :
    (ψ.codRestrict (mo363621_coords A x y y⁻¹) hB).Smooth := by
  let c : k →+* A := ψ.codRestrict A ha
  have h :=
    hs.comp ((mo363621_poly_smooth A).comp (mo363621_laurent_smooth (Polynomial A)))
  refine mo363621_transfer_smooth _ h ψ (mo363621_main_eval A x y hy) hi ?_ _ (mo363621_main_eval_range _ _ _ _) hB
  ext a
  change mo363621_main_eval A x y hy (LaurentPolynomial.C (Polynomial.C (c a))) = ψ a
  simp [mo363621_main_eval, LaurentPolynomial.eval₂_C, c]

private theorem mo363621_inverse_smooth {k F : Type u} [Field k] [Field F]
    (ψ : k →+* F) (A : Subring F) (ha : ∀ a, ψ a ∈ A) (hs : (ψ.codRestrict A ha).Smooth)
    (x y : F) (hi : Function.Injective (mo363621_inverse_eval A x y))
    (hB : ∀ a, ψ a ∈ mo363621_coords A x y 0) :
    (ψ.codRestrict (mo363621_coords A x y 0) hB).Smooth := by
  let c : k →+* A := ψ.codRestrict A ha
  have h :=
    hs.comp ((mo363621_poly_smooth A).comp (mo363621_poly_smooth (Polynomial A)))
  refine mo363621_transfer_smooth _ h ψ (mo363621_inverse_eval A x y) hi ?_ _ (mo363621_inverse_eval_range _ _ _) hB
  ext a
  change mo363621_inverse_eval A x y (Polynomial.C (Polynomial.C (c a))) = ψ a
  simp [mo363621_inverse_eval, c]

private theorem mo363621_germ_intersection {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {J : Type v} [Nonempty J] (U : J → X.Opens) [∀ i, Nonempty (U i)]
    [Nonempty (⊤ : X.Opens)]
    (glue : ∀ a : ∀ i, Γ(X, U i),
      (∀ i j,
        (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) (a i) =
          (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) (a j)) →
      ∃ s : Γ(X, ⊤), ∀ i,
        (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op) s = a i) :
    Set.range (X.germToFunctionField ⊤) =
      {c | ∀ i, c ∈ Set.range (X.germToFunctionField (U i))} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩ i
    refine ⟨(X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op) s, ?_⟩
    exact congrArg (fun m => m s) (mo363621_functionField_restrict X (le_top : U i ≤ ⊤))
  · intro hc
    choose a ha using hc
    have hc' (i j : J) :
        (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) (a i) =
          (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) (a j) := by
      letI : Nonempty (U i ⊓ U j : X.Opens) :=
        ⟨⟨genericPoint X, mo363621_generic_mem X (U i), mo363621_generic_mem X (U j)⟩⟩
      apply X.germToFunctionField_injective (U i ⊓ U j)
      change ((X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) ≫
        X.germToFunctionField (U i ⊓ U j)) (a i) =
        ((X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) ≫
        X.germToFunctionField (U i ⊓ U j)) (a j)
      rw [mo363621_functionField_restrict, mo363621_functionField_restrict, ha i, ha j]
    obtain ⟨s, hs⟩ := glue a hc'
    let i : J := Classical.choice inferInstance
    refine ⟨s, ?_⟩
    rw [← mo363621_functionField_restrict X (le_top : U i ≤ ⊤),
      CommRingCat.comp_apply, hs i, ha i]

open Cardinal

private theorem mo363621_smooth_affine_sections {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    {U : X.Opens} (hU : IsAffineOpen U) :
    let ψ := (f.appLE ⊤ U le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    ψ.Smooth := by
  let ψ := (f.appLE ⊤ U le_top).hom
  exact RingHom.Smooth.comp
    (RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm
      (RingHom.Smooth.id _))
    (f.smooth_appLE (isAffineOpen_top _) hU le_top)

private theorem mo363621_finiteType_cardinal {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] : Cardinal.mk R ≤ Cardinal.mk (k × ℕ) := by
  obtain ⟨n, e, he⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType k R by infer_instance)
  have he' : Cardinal.mk R ≤ Cardinal.mk (MvPolynomial (Fin n) k) :=
    by simpa only [Cardinal.lift_id] using Cardinal.lift_mk_le_lift_mk_of_surjective (f := e) he
  have hmk : Cardinal.mk (MvPolynomial (Fin n) k) ≤ max (Cardinal.mk k) ℵ₀ := by
    refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
    have hf : Cardinal.lift.{u} (Cardinal.mk (Fin n)) ≤ Cardinal.aleph0 := by
      simpa only [Cardinal.lift_aleph0] using
        (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α := Fin n)))
    simpa only [Cardinal.lift_uzero] using
      (max_le (max_le (le_max_left (Cardinal.mk k) ℵ₀)
        (hf.trans (le_max_right (Cardinal.mk k) ℵ₀))) (le_max_right (Cardinal.mk k) ℵ₀))
  have hk : Cardinal.mk k ≤ Cardinal.mk (k × ℕ) :=
    Cardinal.mk_le_of_injective (f := fun a : k => (a, (0 : ℕ))) (fun _ _ h => congrArg Prod.fst h)
  have hnat : ℵ₀ ≤ Cardinal.mk (k × ℕ) := by
    have := Cardinal.mk_le_of_injective (f := fun a : ULift.{u} ℕ => ((0 : k), a.down))
      (fun a b h => ULift.ext _ _ (congrArg Prod.snd h))
    simpa using this
  exact he'.trans (hmk.trans (max_le hk hnat))

private theorem mo363621_adjoin_subring {k R K : Type u} [Field k] [CommRing R] [Field K]
    (ψ : k →+* R) (hψ : ψ.Smooth) (ρ : R →+* K) :
    ∃ L : List K, ρ.range = Subring.closure (((ρ.comp ψ).range : Set K) ∪ {x | x ∈ L}) := by
  classical
  letI : Algebra k R := ψ.toAlgebra
  haveI : Algebra.Smooth k R := RingHom.smooth_algebraMap.mp hψ
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType k R by infer_instance).out
  let L := s.toList.map ρ
  have hrange : ρ '' (Set.range ψ ∪ (s : Set R)) =
      (Set.range (ρ.comp ψ)) ∪ {x | x ∈ L} := by
    change ρ '' (Set.range ψ ∪ (s : Set R)) = Set.range (ρ ∘ ψ) ∪ {x | x ∈ L}
    rw [Set.image_union, Set.range_comp]
    congr 1
    ext x
    simp [L]
  refine ⟨L, ?_⟩
  have hsub : Subring.closure (Set.range ψ ∪ (s : Set R)) = ⊤ := by
    have h := congrArg Subalgebra.toSubring hs
    rw [Algebra.adjoin_eq_ring_closure,
      (show (⊤ : Subalgebra k R).toSubring = ⊤ from rfl)] at h
    simpa [RingHom.algebraMap_toAlgebra, Set.union_comm] using h
  have hh : (⊤ : Subring R).map ρ = ρ.range := by
    ext x
    simp [Subring.mem_map]
  rw [← hh, ← hsub, RingHom.map_closure, hrange]
  rfl

open Opposite

private noncomputable def mo363621_ScalarMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X,U) :=
  (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem mo363621_germ_scalar {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    [Nonempty U] [Nonempty (⊤ : X.Opens)] :
    (X.germToFunctionField U).hom.comp (mo363621_ScalarMap f U) =
      (X.germToFunctionField ⊤).hom.comp (globalSectionsRingHom f) := by
  have h := mo363621_functionField_restrict (X := X) (le_top : U ≤ ⊤)
  ext a
  change X.germToFunctionField U ((f.appLE ⊤ U le_top)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) =
    X.germToFunctionField ⊤ (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a))
  have hs : f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
      f.appLE ⊤ U le_top := by
    simp [Scheme.Hom.appLE]
  rw [← hs, ← CommRingCat.comp_apply, Category.assoc, h]
  rfl

private abbrev mo363621_Affine (X : Scheme.{u}) :=
  {U : X.Opens // IsAffineOpen U ∧ Nonempty U}

private theorem mo363621_affine_cover {X : Scheme.{u}} :
    (⨆ i : mo363621_Affine X, i.val) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact le_iSup (fun i : mo363621_Affine X => i.val) ⟨U, hU, ⟨⟨x, hx⟩⟩⟩ hx

private theorem mo363621_allAffine_germs {X : Scheme.{u}} [IsIntegral X]
    [Nonempty (⊤ : X.Opens)] :
    let U : mo363621_Affine X → X.Opens := Subtype.val
    letI (i : mo363621_Affine X) : Nonempty (U i) := i.property.2
    Set.range (X.germToFunctionField ⊤) =
      {c | ∀ i, c ∈ Set.range (X.germToFunctionField (U i))} := by
  let U : mo363621_Affine X → X.Opens := Subtype.val
  letI (i : mo363621_Affine X) : Nonempty (U i) := i.property.2
  haveI : Nonempty (mo363621_Affine X) := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨_, ⟨W, hW, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨W, hW, ⟨⟨x, hx⟩⟩⟩⟩
  apply mo363621_germ_intersection U
  intro a ha
  have hcov : (⊤ : X.Opens) ≤ iSup U := (mo363621_affine_cover (X := X)).ge
  obtain ⟨s, hs, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top)
    hcov a ha
  exact ⟨s, hs⟩

private theorem mo363621_germ_function_probe {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [Nonempty (⊤ : X.Opens)] (f : X ⟶ Spec (CommRingCat.of k))
    {F : Type u} [Field F] (γ : X.functionField →+* F) :
    let ψ := γ.comp ((X.germToFunctionField ⊤).hom.comp (globalSectionsRingHom f))
    ∃ (p : Spec (CommRingCat.of F) ⟶ X),
      p ≫ f = Spec.map (CommRingCat.ofHom ψ) ∧ Function.Injective p.appTop ∧
        (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom =
          γ.comp (X.germToFunctionField ⊤).hom := by
  let p := Spec.map (CommRingCat.ofHom γ) ≫ X.fromSpecStalk (genericPoint X)
  have he : (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom =
      γ.comp (X.germToFunctionField ⊤).hom := by
    have hh : p ≫ X.toSpecΓ = Spec.map (X.germToFunctionField ⊤ ≫ CommRingCat.ofHom γ) := by
      dsimp only [p]
      rw [Category.assoc, X.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
      rfl
    rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp] at hh
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp hh)
  let ψ := γ.comp ((X.germToFunctionField ⊤).hom.comp (globalSectionsRingHom f))
  refine ⟨p, ?_, ?_, he⟩
  · apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (p ≫ f).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop
    rw [← Scheme.ΓSpecIso_inv_naturality]
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of F)).hom).mp
    rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    ext a
    change ((p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom)
      (globalSectionsRingHom f a) = _
    rw [he]
    rfl
  · intro a b hab
    apply X.germToFunctionField_injective ⊤
    apply γ.injective
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← he]
    exact congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom hab

private structure mo363621_Coefficients {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k)) where
  [topNonempty : Nonempty (⊤ : X.Opens)]
  J : Type u
  A : Subring X.functionField
  B : J → Subring X.functionField
  kMap : k →+* X.functionField
  kMap_eq : kMap = (X.germToFunctionField ⊤).hom.comp (globalSectionsRingHom f)
  kA : ∀ a, kMap a ∈ A
  kB : ∀ i a, kMap a ∈ B i
  label : J ↪ k × ℕ
  g : ∀ i, B i
  h : J → A
  g_ne : ∀ i, (g i : X.functionField) ≠ 0
  h_ne : ∀ i, (h i : X.functionField) ≠ 0
  loc : ∀ i, mo363621_localRing A (h i : X.functionField) =
    mo363621_localRing (B i) (g i : X.functionField)
  rootSmooth : (kMap.codRestrict A kA).Smooth
  chartSmooth : ∀ i, (kMap.codRestrict (B i) (kB i)).Smooth
  globalRange : Set.range (X.germToFunctionField ⊤) = {x | x ∈ A ∧ ∀ i : J, x ∈ B i}

private theorem mo363621_range_smooth {k R F : Type u} [Field k] [CommRing R] [Field F]
    (ψ : k →+* R) (hψ : ψ.Smooth) (ρ : R →+* F) (hinj : Function.Injective ρ) :
    ((ρ.comp ψ).codRestrict ρ.range (fun a => show (ρ.comp ψ) a ∈ ρ.range from ⟨ψ a, rfl⟩)).Smooth := by
  let e := RingEquiv.ofBijective ρ.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  have he : e.toRingHom.comp ψ = (ρ.comp ψ).codRestrict ρ.range (fun a => show (ρ.comp ψ) a ∈ ρ.range from ⟨ψ a, rfl⟩) := by
    ext a
    rfl
  rw [← he]
  exact RingHom.Smooth.respectsIso.1 ψ e hψ

private theorem mo363621_coefficients {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] :
    Nonempty (mo363621_Coefficients f) := by
  classical
  let K := X.functionField
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let J₀ := mo363621_Affine X
  let U (i : J₀) := i.val
  letI (i : J₀) : Nonempty (U i) := i.property.2
  have hNonempty : Nonempty J₀ := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    exact ⟨⟨W, hW, ⟨⟨genericPoint X,hx⟩⟩⟩⟩
  let i₀ : J₀ := hNonempty.some
  let ρ (i : J₀) := (X.germToFunctionField (U i)).hom
  let A₀ (i : J₀) : Subring K := (ρ i).range
  let J := Set.range A₀
  let B (i : J) : Subring K := i.val
  let iV (i : J) : J₀ := i.property.choose
  have hV (i : J) : A₀ (iV i) = B i := i.property.choose_spec
  let ψ := (X.germToFunctionField ⊤).hom.comp (globalSectionsRingHom f)
  let κ (i : J₀) := mo363621_ScalarMap f (U i)
  have he (i : J₀) : (ρ i).comp (κ i) = ψ :=
    mo363621_germ_scalar f (U i)
  have hsm (i : J₀) : (κ i).Smooth := mo363621_smooth_affine_sections f i.property.1
  have hsc (i : J₀) (a : k) : ψ a ∈ A₀ i := ⟨κ i a,
    DFunLike.congr_fun (he i) a⟩
  have hb (i : J) (a : k) : ψ a ∈ B i := hV i ▸ hsc (iV i) a
  have hs (i : J₀) : (ψ.codRestrict (A₀ i) (hsc i)).Smooth := by
    have hc := mo363621_range_smooth (κ i) (hsm i) (ρ i)
      (X.germToFunctionField_injective (U i))
    have hEq : ψ.codRestrict (A₀ i) (hsc i) =
        ((ρ i).comp (κ i)).codRestrict (A₀ i)
          (fun a => show ((ρ i).comp (κ i)) a ∈ A₀ i from ⟨κ i a, rfl⟩) := by
      ext a
      exact DFunLike.congr_fun (he i).symm a
    rwa [hEq]
  have hSmooth (i : J) : (ψ.codRestrict (B i) (hb i)).Smooth := by
    have aux (D : Subring K) (hD : A₀ (iV i) = D) (h : ∀ a, ψ a ∈ D) :
        (ψ.codRestrict D h).Smooth := by
      subst D
      exact hs (iV i)
    exact aux (B i) (hV i) (hb i)
  have hfinit (i : J) : ∃ L : List K, B i =
      Subring.closure ((ψ.range : Set K) ∪ {x | x ∈ L}) := by
    rw [← hV i, ← he (iV i)]
    exact mo363621_adjoin_subring (κ (iV i)) (hsm (iV i)) (ρ (iV i))
  have hcard : Cardinal.mk K ≤ Cardinal.mk (k × ℕ) := by
    letI : IsFractionRing Γ(X, U i₀) K :=
      functionField_isFractionRing_of_isAffineOpen X _ i₀.property.1
    rw [IsFractionRing.cardinalMk (R := Γ(X, U i₀)) K]
    letI : Algebra k Γ(X, U i₀) := (κ i₀).toAlgebra
    letI : Algebra.Smooth k Γ(X, U i₀) := RingHom.smooth_algebraMap.mp (hsm i₀)
    exact mo363621_finiteType_cardinal (k := k)
  obtain ⟨label⟩ := mo363621_cardinal_labels ψ B Subtype.val_injective hfinit hcard
  have hloc (i : J) : ∃ (h : A₀ i₀) (g : B i),
      (h : K) ≠ 0 ∧ (g : K) ≠ 0 ∧
        mo363621_localRing (A₀ i₀) (h : K) = mo363621_localRing (B i) (g : K) := by
    rw [← hV i]
    exact mo363621_common_functionField_localizations X i₀.property.1 (iV i).property.1
  choose h g hh hg heq using hloc
  refine ⟨{
    J := J
    A := A₀ i₀
    B := B
    kMap := ψ
    kMap_eq := rfl
    kA := hsc i₀
    kB := hb
    label := label
    g := g
    h := h
    g_ne := hg
    h_ne := hh
    loc := heq
    rootSmooth := hs i₀
    chartSmooth := hSmooth
    globalRange := ?_ }⟩
  ext x
  have heq := mo363621_allAffine_germs (X := X)
  rw [heq]
  change (∀ i : J₀, x ∈ A₀ i) ↔ x ∈ A₀ i₀ ∧ ∀ i : J, x ∈ B i
  constructor
  · intro hm
    exact ⟨hm i₀, fun i => hV i ▸ hm (iV i)⟩
  · rintro ⟨_, hm⟩ i
    exact hm ⟨A₀ i, Set.mem_range_self i⟩

private theorem mo363621_map_localRing {K F : Type u} [Field K] [Field F]
    (γ : K →+* F) (A : Subring K) (x : K) :
    (mo363621_localRing A x).map γ = mo363621_localRing (A.map γ) (γ x) := by
  unfold mo363621_localRing
  rw [RingHom.map_closure, Set.image_union, Set.image_singleton, map_inv₀]
  rfl

namespace mo363621_Coefficients

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
variable {f : X ⟶ Spec (CommRingCat.of k)} (D : mo363621_Coefficients f)

private noncomputable def marked :
    mo363621_MarkedRings k (mo363621_F X.functionField) := by
  let K := X.functionField
  let γ := mo363621_Fcoeff K
  let ψ := γ.comp D.kMap
  let A := D.A.map γ
  let B (i : D.J) := (D.B i).map γ
  let t := mo363621_Ft K
  let y := mo363621_Fy K
  let h (i : D.J) : A := (D.A.equivMapOfInjective γ γ.injective) (D.h i)
  let g (i : D.J) : B i := ((D.B i).equivMapOfInjective γ γ.injective) (D.g i)
  refine {
    J := D.J
    scalar := ψ
    A := A
    B := B
    kA := fun a => ⟨D.kMap a, D.kA a, rfl⟩
    kB := fun i a => ⟨D.kMap a, D.kB i a, rfl⟩
    t := t
    y := y
    t_ne := mo363621_Ft_ne K
    y_ne := mo363621_Fy_ne K
    label := D.label
    label_inj := D.label.injective
    y_sub_ne := fun i => mo363621_Fy_sub_ne K (D.kMap (D.label i).1)
    g := g
    h := h
    g_ne := fun i hz => D.g_ne i (γ.injective (hz.trans (map_zero γ).symm))
    h_ne := fun i hz => D.h_ne i (γ.injective (hz.trans (map_zero γ).symm))
    opens := ?_ }
  intro i
  change mo363621_localRing A (γ (D.h i : K)) =
    mo363621_localRing (B i) (γ (D.g i : K))
  rw [← mo363621_map_localRing, ← mo363621_map_localRing, D.loc]

private theorem markedChartsSmooth :
    ∀ i, Smooth (mo363621_scalarSpec D.marked.scalar (D.marked.charts i) (D.marked.scalars i)) := by
  let K := X.functionField
  let γ := mo363621_Fcoeff K
  let M := D.marked
  have ha : (M.scalar.codRestrict M.A M.kA).Smooth :=
    mo363621_map_smooth γ D.kMap D.A D.kA D.rootSmooth M.kA
  have hb (i : D.J) : (M.scalar.codRestrict (M.B i) (M.kB i)).Smooth :=
    mo363621_map_smooth γ D.kMap (D.B i) (D.kB i) (D.chartSmooth i) (M.kB i)
  obtain ⟨hRoot, hUnit, hInv⟩ := mo363621_basicChartEvaluations D.A
  intro i
  apply HasRingHomProperty.Spec_iff.mpr
  change (M.scalar.codRestrict (M.charts i) (M.scalars i)).Smooth
  cases i with
  | root =>
      exact mo363621_root_smooth M.scalar M.A M.kA ha M.t M.y M.t_ne hRoot (M.scalars .root)
  | yUnit =>
      exact mo363621_main_smooth M.scalar M.A M.kA ha M.t M.y M.y_ne hUnit (M.scalars .yUnit)
  | inverse =>
      exact mo363621_inverse_smooth M.scalar M.A M.kA ha M.t⁻¹ M.y⁻¹ hInv (M.scalars .inverse)
  | marked i =>
      have hv : M.v i ≠ 0 :=
        mul_ne_zero (M.y_sub_ne i) (pow_ne_zero _ (inv_ne_zero M.t_ne))
      have h := (mo363621_markerEval_restrict (D.B i) (D.g i : K) (D.kMap (D.label i).1)
        (D.label i).2 (D.g_ne i) hv).1
      exact mo363621_main_smooth M.scalar (M.B i) (M.kB i) (hb i)
        (mo363621_u M.t (M.g i : mo363621_F K)) (M.v i) hv h (M.scalars (.marked i))

private theorem markedChartConstants (i : D.J) (x : mo363621_F X.functionField)
    (ha : x ∈ D.marked.A) (hx : x ∈ D.marked.C i) : x ∈ D.marked.B i := by
  let K := X.functionField
  let γ := mo363621_Fcoeff K
  let M := D.marked
  obtain ⟨z, _, hEq⟩ := ha
  have hv : M.v i ≠ 0 :=
    mul_ne_zero (M.y_sub_ne i) (pow_ne_zero _ (inv_ne_zero M.t_ne))
  refine ⟨z, ?_, hEq⟩
  apply (mo363621_markerEval_restrict (D.B i) (D.g i : K) (D.kMap (D.label i).1)
    (D.label i).2 (D.g_ne i) hv).2 z
  rwa [hEq]

private theorem markedProbe : ∃ (p : Spec (CommRingCat.of (mo363621_F X.functionField)) ⟶ X),
    p ≫ f = Spec.map (CommRingCat.ofHom D.marked.scalar) ∧ Function.Injective p.appTop ∧
    Set.range (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (mo363621_F X.functionField))).hom) =
      {x | x ∈ D.marked.A ∧ ∀ i, x ∈ D.marked.B i} := by
  letI := D.topNonempty
  let K := X.functionField
  let γ := mo363621_Fcoeff K
  obtain ⟨p, hp, hi, he⟩ := mo363621_germ_function_probe f γ
  refine ⟨p, ?_, hi, ?_⟩
  · have hs : D.marked.scalar = γ.comp D.kMap := rfl
    rwa [hs, D.kMap_eq]
  · have hr : Set.range (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (mo363621_F K))).hom) =
        γ '' Set.range (X.germToFunctionField ⊤) := by
      change Set.range (p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (mo363621_F K))).hom).hom = _
      rw [he]
      exact Set.range_comp (γ : K → mo363621_F K) ((X.germToFunctionField ⊤) : Γ(X, ⊤) → K)
    rw [hr, D.globalRange]
    ext x
    constructor
    · rintro ⟨z, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨z, ha, rfl⟩, fun i => ⟨z, hb i, rfl⟩⟩
    · rintro ⟨⟨z, ha, rfl⟩, hb⟩
      refine ⟨z, ⟨ha, fun i => ?_⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hb i
      exact γ.injective hwz ▸ hw

include D in
private theorem toGlueInput : Nonempty (mo363621_GlueInput f) := by
  obtain ⟨p, hp, hi, hr⟩ := D.markedProbe
  exact ⟨{
    F := mo363621_F X.functionField
    M := D.marked
    probe := p
    probe_fac := hp
    probe_inj := hi
    probe_range := hr
    anchorConstants := fun _ hR hU hV => mo363621_anchor_constant D.A hR hU hV
    chartConstants := D.markedChartConstants
    chartSmooth := D.markedChartsSmooth }⟩

end mo363621_Coefficients


namespace S99

theorem sectionFamily {I : Type u} {X : Scheme.{u}} {U : I → Scheme.{u}}
    (j : ∀ i, U i ⟶ X) (H : IsColimit (Cofan.mk X j)) (a : ∀ i, Γ(U i, ⊤)) :
    ∃! b : Γ(X, ⊤), ∀ i, (j i).appTop b = a i := by
  let R := CommRingCat.of (FreeCommRing PUnit.{u + 1})
  let t : R := FreeCommRing.of PUnit.unit
  let ev {Y : Scheme.{u}} (b : Γ(Y, ⊤)) : R ⟶ Γ(Y, ⊤) :=
    CommRingCat.ofHom (FreeCommRing.lift fun _ => b)
  let coord {Y : Scheme.{u}} (b : Γ(Y, ⊤)) : Y ⟶ Spec R :=
    Y.toSpecΓ ≫ Spec.map (ev b)
  have evaluate {Y : Scheme.{u}} (b : Γ(Y, ⊤)) :
      (coord b).appTop ((Scheme.ΓSpecIso R).inv t) = b := by
    change ((Scheme.ΓSpecIso R).inv ≫ (coord b).appTop) t = _
    dsimp only [coord]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    exact FreeCommRing.lift_of (fun _ => b) PUnit.unit
  have natural {Y Z : Scheme.{u}} (p : Y ⟶ Z) (b : Γ(Z, ⊤)) :
      p ≫ coord b = coord (p.appTop b) := by
    dsimp only [coord]
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply FreeCommRing.hom_ext
    intro i
    simp [ev, CommRingCat.hom_comp]
  let g : X ⟶ Spec R := Cofan.IsColimit.desc H (fun i => coord (a i))
  have hg (i : I) : j i ≫ g = coord (a i) := Cofan.IsColimit.fac H _ i
  refine ⟨g.appTop ((Scheme.ΓSpecIso R).inv t), fun i => ?_, fun c hc => ?_⟩
  · rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg, evaluate]
  · have heq : coord c = g := Cofan.IsColimit.hom_ext H _ _ fun i => by
      change j i ≫ coord c = j i ≫ g
      rw [natural, hc i, hg]
    rw [← heq, evaluate]

noncomputable def sectionsEquiv {I : Type u} {X : Scheme.{u}} {U : I → Scheme.{u}}
    (j : ∀ i, U i ⟶ X) (H : IsColimit (Cofan.mk X j)) :
    Γ(X, ⊤) ≃+* (∀ i, Γ(U i, ⊤)) :=
  RingEquiv.ofBijective (RingHom.pi (fun i => (j i).appTop.hom)) (by
    constructor
    · intro a b hab
      obtain ⟨c, _, hc⟩ := sectionFamily j H (fun i => (j i).appTop b)
      exact (hc a (congrFun hab)).trans (hc b fun _ => rfl).symm
    · intro a
      obtain ⟨b, hb, _⟩ := sectionFamily j H a
      exact ⟨b, funext hb⟩)

private theorem diagonalBaseChange {A B X S : Scheme.{u}}
    (a : A ⟶ X) (b : B ⟶ X) (f : X ⟶ S) :
    IsPullback (pullback.fst a b ≫ a) (pullback.mapDesc a b f) (pullback.diagonal f)
      (pullback.map _ _ _ _ a b (𝟙 S) (by simp) (by simp)) := by
  let l := pullback.lift (𝟙 X) f (f := f) (g := 𝟙 S) (by simp)
  have hl₁ : l ≫ pullback.fst f (𝟙 S) = 𝟙 X := pullback.lift_fst ..
  have hl₂ : l ≫ pullback.snd f (𝟙 S) = f := pullback.lift_snd ..
  exact .of_iso (pullback_fst_map_snd_isPullback f (𝟙 _) (a ≫ l) (b ≫ l))
    (asIso (pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (pullback.fst _ _)
      (by simp [hl₁]) (by simp [hl₁]))) (.refl _)
    (pullback.congrHom (by simp [hl₂]) (by simp [hl₂])) (.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, asIso_hom, Category.assoc,
      hl₁, pullback.map, pullback.lift_fst_assoc])
    (by apply pullback.hom_ext <;>
        simp only [asIso_hom, pullback.congrHom, pullback.mapDesc, pullback.map,
          Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp])
    (by simp)
    (by apply pullback.hom_ext <;>
        simp only [Iso.refl_hom, asIso_hom, pullback.congrHom, pullback.map, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id, Category.id_comp, hl₁])

private theorem separatedOnSingleChart {U X S : Scheme.{u}} (m : U ⟶ X)
    (f : X ⟶ S) [Mono m] (h : IsSeparated (m ≫ f)) :
    IsClosedImmersion (pullback.mapDesc m m f) := by
  have hproj : pullback.fst m m = pullback.snd m m :=
    (cancel_mono m).mp pullback.condition
  have hdesc : pullback.mapDesc m m f = pullback.fst m m ≫ pullback.diagonal (m ≫ f) := by
    apply pullback.hom_ext
    · simp only [pullback.mapDesc, pullback.map, pullback.lift_fst, Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · simp only [pullback.mapDesc, pullback.map, pullback.lift_snd, Category.assoc,
        pullback.diagonal_snd, Category.comp_id, hproj]
  rw [hdesc]
  letI := h
  haveI : IsIso (pullback.fst m m) := by
    haveI : IsIso (pullback.diagonal m) := inferInstance
    rw [(IsIso.inv_eq_of_hom_inv_id (pullback.diagonal_fst m)).symm]
    infer_instance
  infer_instance

theorem separatedSigma {I : Type u} {U : I → Scheme.{u}} {S : Scheme.{u}}
    (g : ∀ i, U i ⟶ S) (hg : ∀ i, IsSeparated (g i)) :
    IsSeparated (Sigma.desc g) := by
  let X := ∐ U
  let f : X ⟶ S := Sigma.desc g
  let 𝒰 := sigmaOpenCover U
  change IsSeparated f
  constructor
  let 𝒱 := Scheme.Pullback.openCoverOfLeftRight.{u} 𝒰 𝒰 f f
  refine MorphismProperty.of_zeroHypercover_target (P := @IsClosedImmersion) 𝒱 fun i ↦ ?_
  let a := 𝒰.f i.1
  let b := 𝒰.f i.2
  change IsClosedImmersion (pullback.snd (pullback.diagonal f)
    (pullback.map _ _ _ _ a b (𝟙 S) (by simp [a]) (by simp [b])))
  have hbase := diagonalBaseChange a b f
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) hbase.isoPullback.hom,
    IsPullback.isoPullback_hom_snd]
  change IsClosedImmersion (pullback.mapDesc (Sigma.ι U i.1) (Sigma.ι U i.2) f)
  let i' : I := i.1
  let j' : I := i.2
  change IsClosedImmersion (pullback.mapDesc (Sigma.ι U i') (Sigma.ι U j') f)
  by_cases hij : i' = j'
  · have hm : Sigma.ι U i' ≫ f = g i' := Sigma.ι_desc g i'
    have he : IsClosedImmersion (pullback.mapDesc (Sigma.ι U i') (Sigma.ι U i') f) :=
      separatedOnSingleChart (Sigma.ι U i') f (hm.symm ▸ hg i')
    exact hij ▸ he
  · letI := isEmpty_pullback_sigmaι_of_ne U hij
    infer_instance


-- The openness lemma is from the earlier factory retry 208eb860950643c3a3da1c43102494f8.
private theorem mo363621_component_open {T : Type u} [TopologicalSpace T]
    (loc : ∀ x : T, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ IsIrreducible U)
    {Z : Set T} (hZ : Z ∈ irreducibleComponents T) : IsOpen Z := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hUi⟩ := loc x
  have hZi : IsIrreducible Z := hZ.1
  have hZU : Z ⊆ closure U := by
    intro y hy
    rw [mem_closure_iff]
    intro V hV hyV
    obtain ⟨z, _, hzU, hzV⟩ := hZi.2 U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
    exact ⟨z, hzV, hzU⟩
  have hUZ : U ⊆ Z :=
    subset_closure.trans (hZ.2 hUi.closure hZU)
  exact Filter.mem_of_superset (hU.mem_nhds hxU) hUZ

theorem sectionsEquiv_apply {I : Type u} {X : Scheme.{u}} {U : I → Scheme.{u}}
    (j : ∀ i, U i ⟶ X) (H : IsColimit (Cofan.mk X j)) (a : Γ(X, ⊤)) (i : I) :
    sectionsEquiv j H a i = (j i).appTop a := rfl

theorem scalar_natural {k : Type u} [Field k] {X Y : Scheme.{u}}
    (j : Y ⟶ X) (f : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    (j.appTop) (globalSectionsRingHom f a) = globalSectionsRingHom (j ≫ f) a := by
  simp only [globalSectionsRingHom, RingHom.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.comp_appTop]

noncomputable def sectionsAlgEquiv {I : Type u} {k : Type u} [Field k]
    {X : Scheme.{u}} {U : I → Scheme.{u}}
    (j : ∀ i, U i ⟶ X) (H : IsColimit (Cofan.mk X j)) (f : X ⟶ Spec (CommRingCat.of k))
    (fi : ∀ i, U i ⟶ Spec (CommRingCat.of k)) (hfi : ∀ i, j i ≫ f = fi i) :
    letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
    letI (i : I) : Algebra k Γ(U i, ⊤) := (globalSectionsRingHom (fi i)).toAlgebra
    Γ(X, ⊤) ≃ₐ[k] (∀ i, Γ(U i, ⊤)) := by
  letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
  letI (i : I) : Algebra k Γ(U i, ⊤) := (globalSectionsRingHom (fi i)).toAlgebra
  refine AlgEquiv.ofRingEquiv (f := sectionsEquiv j H) fun a => ?_
  funext i
  change sectionsEquiv j H (globalSectionsRingHom f a) i =
    globalSectionsRingHom (fi i) a
  rw [sectionsEquiv_apply, scalar_natural, hfi]

def HasModel {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of k)), Smooth g ∧ IsSeparated g ∧
    (letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
     letI : Algebra k Γ(Y, ⊤) := (globalSectionsRingHom g).toAlgebra
     Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(Y, ⊤)))

theorem modelOfCoproduct {I : Type u} {k : Type u} [Field k]
    {X : Scheme.{u}} {U : I → Scheme.{u}}
    (j : ∀ i, U i ⟶ X) (H : IsColimit (Cofan.mk X j)) (f : X ⟶ Spec (CommRingCat.of k))
    (hi : ∀ i, HasModel (j i ≫ f)) : HasModel f := by
  classical
  choose Y g hsm hsep he using hi
  let g' := Sigma.desc g
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u,u})
  refine ⟨∐ Y, g', IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) hsm,
    separatedSigma g hsep, ?_⟩
  letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
  letI : Algebra k Γ(∐ Y, ⊤) := (globalSectionsRingHom g').toAlgebra
  letI (i : I) : Algebra k Γ(U i, ⊤) := (globalSectionsRingHom (j i ≫ f)).toAlgebra
  letI (i : I) : Algebra k Γ(Y i, ⊤) := (globalSectionsRingHom (g i)).toAlgebra
  let ex := sectionsAlgEquiv j H f (fun i => j i ≫ f) (fun _ => rfl)
  let ey := sectionsAlgEquiv (Sigma.ι Y) (coproductIsCoproduct Y) g' g (fun i => by
    exact Sigma.ι_desc g i)
  exact ⟨ex.trans ((AlgEquiv.piCongrRight fun i => (he i).some).trans ey.symm)⟩

theorem modelOfIntegralComponents {k : Type u} [Field k] {X : Scheme.{u}} [IsReduced X]
    (loc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U)
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : Smooth f)
    (hi : ∀ {U : Scheme.{u}} [IsIntegral U] (g : U ⟶ Spec (CommRingCat.of k)),
      Smooth g → HasModel g) : HasModel f := by
  let I := irreducibleComponents X
  let U (i : I) : X.Opens := ⟨i.val, mo363621_component_open loc i.property⟩
  let j (i : I) : (U i).toScheme ⟶ X := (U i).ι
  have hcov : ⨆ i, (j i).opensRange = ⊤ := by
    ext x
    constructor
    · simp
    · intro _
      refine (le_iSup (fun i => (j i).opensRange) ⟨irreducibleComponent x,
        irreducibleComponent_mem_irreducibleComponents x⟩) ?_
      rw [show (j _).opensRange = U _ from Scheme.Opens.opensRange_ι _]
      exact mem_irreducibleComponent
  have hdisj : Pairwise (fun i j' => Disjoint ((j i).opensRange) ((j j').opensRange)) := by
    intro i j' hne
    change Disjoint ((U i).ι.opensRange) ((U j').ι.opensRange)
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, ← TopologicalSpace.Opens.coe_disjoint]
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨W, hWopen, hxW, hWirr⟩ := loc x
    have leClosure (Z : Set X) (hZ : IsIrreducible Z) (hxZ : x ∈ Z) : Z ⊆ closure W := by
      intro y hyZ
      rw [mem_closure_iff]
      intro V hV hyV
      obtain ⟨z, _, hzW, hzV⟩ := hZ.2 W V hWopen hV ⟨x, hxZ, hxW⟩ ⟨y, hyZ, hyV⟩
      exact ⟨z, hzV, hzW⟩
    have hiW := leClosure _ i.property.1 hxi
    have hjW := leClosure _ j'.property.1 hxj
    exact hne (Subtype.ext (le_antisymm
      (hiW.trans (j'.property.2 hWirr.closure hjW))
      (hjW.trans (i.property.2 hWirr.closure hiW))))
  obtain ⟨H⟩ := nonempty_isColimit_cofanMk_of j hcov hdisj
  refine modelOfCoproduct j H f fun i => ?_
  letI : IrreducibleSpace ((U i).toScheme : Type u) :=
    (isIrreducible_iff_irreducibleSpace.mp i.property.1)
  letI : IsIntegral (U i).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  letI : Smooth f := hf
  exact hi (j i ≫ f) inferInstance

end S99



-- Factor and localization lemmas adapted from factory retry 208eb860950643c3a3da1c43102494f8.
private theorem mo363621_component_open {T : Type u} [TopologicalSpace T]
    (loc : ∀ x : T, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ IsIrreducible U)
    {Z : Set T} (hZ : Z ∈ irreducibleComponents T) : IsOpen Z := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hUi⟩ := loc x
  have hZi : IsIrreducible Z := hZ.1
  have hZU : Z ⊆ closure U := by
    intro y hy
    rw [mem_closure_iff]
    intro V hV hyV
    obtain ⟨z, _, hzU, hzV⟩ := hZi.2 U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
    exact ⟨z, hzV, hzU⟩
  have hUZ : U ⊆ Z :=
    subset_closure.trans (hZ.2 hUi.closure hZU)
  exact Filter.mem_of_superset (hU.mem_nhds hxU) hUZ


private theorem mo363621_factor_of_derivative {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (Polynomial R)] [NormalizationMonoid (Polynomial R)]
    (I : Ideal (Polynomial R)) [I.IsPrime] {f : Polynomial R}
    (h0 : f ≠ 0) (hf : f ∈ I) (hd : f.derivative ∉ I) :
    ∃ p q : Polynomial R, Irreducible p ∧ p ∈ I ∧ q ∉ I ∧ f = p * q := by
  classical
  have hex (s : Multiset (Polynomial R)) (h : s.prod ∈ I) :
      ∃ p ∈ s, p ∈ I := by
    induction s using Multiset.induction_on with
    | empty => exact ((Ideal.IsPrime.ne_top inferInstance)
        (Ideal.eq_top_of_isUnit_mem I (by simpa using h) isUnit_one)).elim
    | cons a s ih =>
      rw [Multiset.prod_cons] at h
      rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with ha | hs
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨p, hp, hpI⟩ := ih hs
        exact ⟨p, Multiset.mem_cons_of_mem hp, hpI⟩
  let s := UniqueFactorizationMonoid.normalizedFactors f
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors h0
  have hu' : s.prod * ↑u ∈ I := hu ▸ hf
  have hs : s.prod ∈ I := by
    rcases (Ideal.IsPrime.mem_or_mem inferInstance hu') with h | h
    · exact h
    · exact ((Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem I h u.isUnit)).elim
  obtain ⟨p, hp, hpI⟩ := hex s hs
  have hp' : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  have hdiv : p ∣ f := (Multiset.dvd_prod hp).trans ⟨↑u, hu.symm⟩
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨p, q, hp', hpI, fun h => hd ?_, hq⟩
  rw [hq, Polynomial.derivative_mul]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_right _ hpI)

private theorem mo363621_localize_factor {R : Type u} [CommRing R] (p q g : R) :
    let I := Ideal.span ({p * q} : Set R)
    let J := Ideal.span ({p} : Set R)
    let ig := Ideal.Quotient.mk I g
    let iq := Ideal.Quotient.mk I q
    let S := Localization.Away ig
    let sq := algebraMap (R ⧸ I) S iq
    let jqg := Ideal.Quotient.mk J (q * g)
    Nonempty (Localization.Away sq ≃+* Localization.Away jqg) := by
  intro I J ig iq S sq jqg
  let T := Localization.Away sq
  let U := Localization.Away jqg
  let i := Ideal.Quotient.mk I
  let j := Ideal.Quotient.mk J
  let s := algebraMap (R ⧸ I) S
  let t := algebraMap S T
  let u := algebraMap (R ⧸ J) U
  let a := t.comp (s.comp i)
  let b := u.comp j
  have sp : i (p * q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  have jp : j p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J]))
  have aq : IsUnit (a q) :=
    IsLocalization.map_units T ⟨sq, Submonoid.mem_powers _⟩
  have ag : IsUnit (a g) :=
    (IsLocalization.map_units S ⟨ig, Submonoid.mem_powers _⟩).map t
  have ap : a p = 0 := by
    have h : a (p * q) = 0 := by
      change t (s (i (p * q))) = 0
      rw [sp, map_zero, map_zero]
    rw [map_mul] at h
    exact aq.mul_right_cancel (by simpa using h)
  have bu : IsUnit (b q * b g) := by
    rw [← map_mul]
    exact IsLocalization.map_units U ⟨jqg, Submonoid.mem_powers _⟩
  have bq : IsUnit (b q) := isUnit_of_mul_isUnit_left bu
  have bg : IsUnit (b g) := isUnit_of_mul_isUnit_right bu
  let a0 := Ideal.Quotient.lift J a (by
    intro x hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    rw [hr, map_mul, ap, zero_mul])
  let b0 := Ideal.Quotient.lift I b (by
    intro x hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    have hb : b p = 0 := by change u (j p) = 0; rw [jp, map_zero]
    rw [hr, map_mul, map_mul, hb, zero_mul, zero_mul])
  let F : U →+* T := IsLocalization.Away.lift jqg (g := a0) (by
    change IsUnit (a0 (j (q * g)))
    rw [Ideal.Quotient.lift_mk, map_mul]
    exact aq.mul ag)
  let G1 : S →+* U := IsLocalization.Away.lift ig (g := b0) (by
    change IsUnit (b0 (i g))
    rwa [Ideal.Quotient.lift_mk])
  let G : T →+* U := IsLocalization.Away.lift sq (g := G1) (by
    change IsUnit (G1 (s (i q)))
    rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
    exact bq)
  have hF (x : R) : F (b x) = a x := by
    change F (u (j x)) = _
    rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  have hG (x : R) : G (a x) = b x := by
    change G (t (s (i x))) = _
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  refine ⟨RingEquiv.ofRingHom G F ?_ ?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers jqg)
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    change G (F (b x)) = b x
    rw [hF, hG]
  · apply IsLocalization.ringHom_ext (Submonoid.powers sq)
    apply IsLocalization.ringHom_ext (Submonoid.powers ig)
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    change F (G (a x)) = a x
    rw [hG, hF]

open Polynomial

namespace S99

theorem standardEtaleDomainNear {R S : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (Polynomial R)] [NormalizationMonoid (Polynomial R)]
    [CommRing S] [Algebra R S] (P : StandardEtalePresentation R S)
    (p : Ideal S) [p.IsPrime] :
    ∃ q : S, q ∉ p ∧ IsDomain (Localization.Away q) := by
  let f := P.f
  let g := P.g
  let I := Ideal.span ({f} : Set (Polynomial R))
  let T := Localization.Away (AdjoinRoot.mk f g)
  let e : S ≃+* T := (P.equivRing.trans P.P.equivAwayAdjoinRoot).toRingEquiv
  let ρ : Polynomial R →+* T := (algebraMap (AdjoinRoot f) T).comp (AdjoinRoot.mk f)
  let m : Polynomial R →+* S := e.symm.toRingHom.comp ρ
  let px := Ideal.comap m p
  letI : px.IsPrime := Ideal.IsPrime.comap m
  have hf : ρ f = 0 := by
    change algebraMap (AdjoinRoot f) T (AdjoinRoot.mk f f) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  have hg : IsUnit (ρ g) := by
    change IsUnit (algebraMap (AdjoinRoot f) T (AdjoinRoot.mk f g))
    exact IsLocalization.Away.algebraMap_isUnit _
  have hdf : IsUnit (ρ f.derivative) := by
    obtain ⟨a, b, n, h⟩ := P.cond
    have hh := congrArg (fun x => ρ x) h
    change ρ (f.derivative * a + f * b) = ρ (g ^ n) at hh
    simp only [map_add, map_mul, map_pow, hf, zero_mul, add_zero] at hh
    exact isUnit_of_mul_isUnit_left (hh.symm ▸ hg.pow n)
  have hfmem : f ∈ px := by
    change e.symm (ρ f) ∈ p
    rw [hf, map_zero]
    exact p.zero_mem
  have hgnot : g ∉ px := p.notMem_of_isUnit (hg.map e.symm.toRingHom)
  have hdnot : f.derivative ∉ px := p.notMem_of_isUnit (hdf.map e.symm.toRingHom)
  obtain ⟨d, q, hd, hdmem, hqnot, heq⟩ :=
    mo363621_factor_of_derivative px P.monic_f.ne_zero hfmem hdnot
  let J := Ideal.span ({d} : Set (Polynomial R))
  letI : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hd)
  have hqg : Ideal.Quotient.mk J (q * g) ≠ 0 := by
    intro hz
    have hJ : J ≤ px := (Ideal.span_singleton_le_iff_mem px).mpr hdmem
    exact Ideal.IsPrime.mul_notMem ‹px.IsPrime› hqnot hgnot
      (hJ (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  let q' : S := m q
  refine ⟨q', hqnot, ?_⟩
  let T' := Localization.Away (ρ q)
  have hEq : e q' = ρ q := e.apply_symm_apply _
  let eq_loc : Localization.Away q' ≃+* T' :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers q')
      (T := Submonoid.powers (ρ q)) _ _ e (by
        rw [Submonoid.map_powers]
        change Submonoid.powers (e q') = Submonoid.powers (ρ q)
        rw [hEq])
  have hIso :
      Nonempty (T' ≃+* Localization.Away (Ideal.Quotient.mk J (q * g))) := by
    have aux (r : Polynomial R) (hr : r = d * q) :
        Nonempty (Localization.Away
          (algebraMap (AdjoinRoot r) (Localization.Away (AdjoinRoot.mk r g))
            (AdjoinRoot.mk r q)) ≃+* Localization.Away (Ideal.Quotient.mk J (q * g))) := by
      subst r
      exact mo363621_localize_factor d q g
    exact aux f heq
  letI := Localization.Away.isDomain hqg
  exact (eq_loc.trans hIso.some).toMulEquiv.isDomain _

end S99
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace S99

theorem smoothAffineIntegralNeighborhood {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] (p : PrimeSpectrum R) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ Spec (CommRingCat.of R)),
      IsIntegral Y ∧ IsOpenImmersion j ∧ p ∈ Set.range j := by
  letI : Algebra.IsSmoothAt k p.asIdeal := by
    change p ∈ Algebra.smoothLocus k R
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  obtain ⟨a, ha, n, alg, _, H⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p.asIdeal)
  let A := Localization.Away a
  let j₁ := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hm : p ∈ Set.range j₁ := by
    change p ∈ Set.range (PrimeSpectrum.comap (algebraMap R A))
    rw [PrimeSpectrum.localization_away_comap_range _ a]
    exact ha
  obtain ⟨pA, hpA⟩ := hm
  letI : Algebra (MvPolynomial (Fin n) k) A := alg
  let P := H.nonempty_standardEtalePresentation.some
  letI : StrongNormalizationMonoid (Polynomial (MvPolynomial (Fin n) k)) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let pA' : PrimeSpectrum A := pA
  letI : pA'.asIdeal.IsPrime := pA'.isPrime
  obtain ⟨b, hb, hd⟩ := standardEtaleDomainNear P pA'.asIdeal
  let B := Localization.Away b
  let j₂ := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hm₂ : pA ∈ Set.range j₂ := by
    change pA ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range _ b]
    exact hb
  obtain ⟨pB, hpB⟩ := hm₂
  letI : IsDomain B := hd
  refine ⟨_, j₂ ≫ j₁, inferInstance, ?_, ⟨pB, ?_⟩⟩
  · haveI : IsOpenImmersion j₁ := by dsimp [j₁]; infer_instance
    haveI : IsOpenImmersion j₂ := by dsimp [j₂]; infer_instance
    infer_instance
  · rw [Scheme.Hom.comp_apply, hpB, hpA]

theorem smoothIntegralNeighborhood {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] (x : X) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X),
      IsIntegral Y ∧ IsOpenImmersion j ∧ x ∈ Set.range j := by
  let 𝒰 := X.affineCover
  obtain ⟨i, x₀, hx⟩ := 𝒰.exists_eq x
  let V := 𝒰.X i
  letI : IsAffine V := by dsimp [V, 𝒰]; infer_instance
  let j : Spec Γ(V, ⊤) ⟶ X := V.isoSpec.inv ≫ 𝒰.f i
  let p := V.isoSpec.hom x₀
  have hp : j p = x := by
    change (V.isoSpec.inv ≫ 𝒰.f i) (V.isoSpec.hom x₀) = x
    rw [← Scheme.Hom.comp_apply, V.isoSpec.hom_inv_id_assoc]
    exact hx
  let φ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (j ≫ f).appTop ≫
    (Scheme.ΓSpecIso Γ(V, ⊤)).hom
  have hφ : Spec.map φ = j ≫ f := by
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map φ).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (j ≫ f).appTop
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp [φ]
  have hs : Smooth (Spec.map φ) := by
    rw [hφ]
    dsimp [j]
    infer_instance
  letI : Algebra k Γ(V, ⊤) := φ.hom.toAlgebra
  haveI : Algebra.Smooth k Γ(V, ⊤) :=
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)
  obtain ⟨Y, j', hY, hj', y, hy⟩ := smoothAffineIntegralNeighborhood (k := k) p
  letI : IsOpenImmersion j' := hj'
  haveI : IsOpenImmersion j := by dsimp [j]; infer_instance
  exact ⟨Y, j' ≫ j, hY, inferInstance, ⟨y, (congrArg j hy).trans hp⟩⟩

theorem integralOpenModelReduction {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] :
    IsReduced X ∧ (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) := by
  classical
  choose Y j hI hO hx using smoothIntegralNeighborhood f
  letI (x : X) : IsIntegral (Y x) := hI x
  letI (x : X) : IsOpenImmersion (j x) := hO x
  constructor
  · have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
      obtain ⟨y, hy⟩ := hx x
      have h : _root_.IsReduced (X.presheaf.stalk (j x y)) :=
        isReduced_of_injective (asIso ((j x).stalkMap y)).hom.hom
          (asIso ((j x).stalkMap y)).commRingCatIsoToRingEquiv.injective
      rwa [hy] at h
    exact isReduced_of_isReduced_stalk X
  · intro x
    refine ⟨Set.range (j x), (j x).isOpenEmbedding.isOpen_range, hx x, ?_⟩
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Y x)).image (j x)
      (j x).continuous.continuousOn

end S99

theorem S99.reduceExactTargetToIntegral
    (hi : ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
      (f : X ⟶ Spec (CommRingCat.of k)), Smooth f → S99.HasModel f) :
    type_of% @OMA.S_mo_363621.main.{u} := by
  intro k hk X f hf
  letI : Smooth f := hf
  obtain ⟨hr, hl⟩ := S99.integralOpenModelReduction f
  letI : IsReduced X := hr
  exact S99.modelOfIntegralComponents hl f hf (fun g hg => hi k _ g hg)


private theorem mo363621_integral_model {k : Type u} [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : Smooth f) :
    S99.HasModel f := by
  letI : Smooth f := hf
  obtain ⟨D⟩ := mo363621_coefficients f
  obtain ⟨M⟩ := D.toGlueInput
  exact mo363621_of_glueInput f M

theorem OMA.solution : type_of% @OMA.S_mo_363621.main := by
  refine S99.reduceExactTargetToIntegral ?_
  intro k hk X hX f hf
  exact mo363621_integral_model X f hf
