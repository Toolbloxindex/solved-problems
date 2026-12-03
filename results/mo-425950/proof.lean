import OMAStatements.S_mo_425950
open scoped TensorProduct
namespace OMA.Mo425950
universe u
variable {K : Type u} [Field K] {ι : Type u}

theorem supportReduction (σ : K →+* K) (S P : Submodule K (ι →₀ K))
    (hS : ∀ z ∈ S, z.mapRange σ (map_zero σ) ∈ S)
    (hP : ∀ z ∈ S, (∀ i, σ (z i) = z i) → z ∈ P) : S ≤ P := by
  classical
  intro w hw
  generalize hn : w.support.card = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hw0 : w = 0
    · simpa [hw0] using P.zero_mem
    -- Choose a vector of least nonzero support within the support of w.
    let Q (m : ℕ) := ∃ z ∈ S, z.support ⊆ w.support ∧ z.support.card = m ∧ z ≠ 0
    have hex : ∃ m, Q m := ⟨n, w, hw, Finset.Subset.rfl, hn, hw0⟩
    obtain ⟨v, hv, hvs, hvc, hv0⟩ := Nat.find_spec hex
    have hne : v.support.Nonempty := by
      by_contra h
      exact hv0 (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
    obtain ⟨i, hi⟩ := hne
    have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let z := (v i)⁻¹ • v
    have hz : z ∈ S := S.smul_mem _ hv
    have hzi : z i = 1 := by simp [z, Finsupp.smul_apply, hvi]
    have hzs : z.support = v.support := by simp [z, hvi]
    -- Subtraction after applying the twist cancels the normalized coordinate.
    have hfix : ∀ j, σ (z j) = z j := by
      let d := z.mapRange σ (map_zero σ) - z
      have hd : d ∈ S := S.sub_mem (hS z hz) hz
      have hds : d.support ⊆ z.support := by
        intro j hj
        by_contra hj'
        have : z j = 0 := Finsupp.notMem_support_iff.mp hj'
        exact (Finsupp.mem_support_iff.mp hj) (by simp [d, this])
      have hdi : i ∉ d.support := by simp [d, hzi, Finsupp.mem_support_iff]
      have hlt : d.support.card < Nat.find hex :=
        hvc ▸ hzs ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hds, fun h => hdi (h.symm ▸ hzs.symm ▸ hi)⟩)
      have hd0 : d = 0 := by
        by_contra hd0
        exact (Nat.not_lt_of_ge (Nat.find_min' hex
          ⟨d, hd, hds.trans (hzs.symm ▸ hvs), rfl, hd0⟩)) hlt
      intro j
      have he := DFunLike.congr_fun hd0 j
      simpa [d, sub_eq_zero] using he
    have hzP := hP z hz hfix
    let d := w - w i • z
    have hd : d ∈ S := S.sub_mem hw (S.smul_mem _ hz)
    have hds : d.support ⊆ w.support := by
      intro j hj
      by_contra hj'
      have hwj := Finsupp.notMem_support_iff.mp hj'
      have hzj : z j = 0 := Finsupp.notMem_support_iff.mp (fun h => hj' (hvs (hzs ▸ h)))
      exact (Finsupp.mem_support_iff.mp hj) (by simp [d, hwj, hzj])
    have hdi : i ∉ d.support := by simp [d, hzi, Finsupp.mem_support_iff]
    have hlt : d.support.card < n :=
      hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hds, fun h => hdi (h.symm ▸ hvs hi)⟩)
    have hdP := ih _ hlt hd rfl
    simpa [d] using P.add_mem hdP (P.smul_mem (w i) hzP)

section Algebra
open Algebra TensorProduct

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {A : Type u} [CommRing A] [Algebra k A]

noncomputable abbrev scalarTwist (σ : L →ₐ[k] L) :
    L ⊗[k] A →ₐ[k] L ⊗[k] A :=
  Algebra.TensorProduct.map σ (AlgHom.id k A)

theorem repr_scalarTwist (σ : L →ₐ[k] L) (b : Module.Basis ι k A)
    (t : L ⊗[k] A) (i : ι) :
    ((b.baseChange L).repr (scalarTwist σ t)) i = σ (((b.baseChange L).repr t) i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul l a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]

theorem tensor_fixed (σ : L →ₐ[k] L)
    (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (t : L ⊗[k] A) (ht : scalarTwist σ t = t) :
    t ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  let B := b.baseChange L
  let g := Function.invFun (algebraMap k L)
  have hg := Function.leftInverse_invFun (algebraMap k L).injective
  have hg0 : g 0 = 0 := by simpa [g] using hg (0 : k)
  have hr (i) : algebraMap k L (g (B.repr t i)) = B.repr t i := by
    obtain ⟨a, ha⟩ := hfix _ (by rw [← repr_scalarTwist σ b t i, ht])
    rw [← ha]
    exact congrArg (algebraMap k L) (hg a)
  let a := b.repr.symm ((B.repr t).mapRange g hg0)
  refine ⟨a, B.repr.injective (Finsupp.ext fun i => ?_)⟩
  change B.repr (1 ⊗ₜ[k] a) i = _
  simpa [B, a, Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using hr i

theorem tensor_includeRight_injective :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) := by
  let b := Module.Basis.ofVectorSpace k A
  intro a a' h
  apply b.repr.injective
  ext i
  have hh := DFunLike.congr_fun (congrArg (b.baseChange L).repr h) i
  apply (algebraMap k L).injective
  change ((b.baseChange L).repr (1 ⊗ₜ[k] a)) i =
    ((b.baseChange L).repr (1 ⊗ₜ[k] a')) i at hh
  simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using hh

theorem tensor_ideal (σ : L →ₐ[k] L)
    (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (I : Ideal (L ⊗[k] A)) (hI : ∀ t ∈ I, scalarTwist σ t ∈ I) :
    I = Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom
      (Ideal.comap (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I) := by
  let b := Module.Basis.ofVectorSpace k A
  let B := b.baseChange L
  let r : A →+* L ⊗[k] A := Algebra.TensorProduct.includeRight.toRingHom
  let J := Ideal.map r (Ideal.comap r I)
  apply le_antisymm _ (Ideal.map_comap_le)
  let S := (I.restrictScalars L).comap B.repr.symm.toLinearMap
  let P := (J.restrictScalars L).comap B.repr.symm.toLinearMap
  have hs : S ≤ P := by
    apply supportReduction σ.toRingHom S P
    · intro z hz
      have hh : B.repr (scalarTwist σ (B.repr.symm z)) =
          z.mapRange σ.toRingHom (map_zero σ.toRingHom) := by
        ext i
        simp [B, repr_scalarTwist]
      change B.repr.symm (z.mapRange σ.toRingHom (map_zero σ.toRingHom)) ∈ I
      rw [← hh, LinearEquiv.symm_apply_apply]
      exact hI _ hz
    · intro z hz hfixz
      have hh : scalarTwist σ (B.repr.symm z) = B.repr.symm z := by
        apply B.repr.injective
        ext i
        simpa [B, repr_scalarTwist] using hfixz i
      obtain ⟨a, ha⟩ := tensor_fixed σ hfix _ hh
      change B.repr.symm z ∈ J
      rw [← ha]
      apply Ideal.mem_map_of_mem r
      change r a ∈ I
      rw [show r a = B.repr.symm z from ha]
      exact hz
  intro t ht
  have h : B.repr t ∈ S := by simpa [S] using ht
  change t ∈ J
  simpa [P] using hs h

end Algebra
section Affine

open Algebra TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {A : Type u} [CommRing A] [Algebra k A]

noncomputable abbrev affineProj (k L A : Type u) [Field k] [Field L] [Algebra k L]
    [CommRing A] [Algebra k A] :
    Spec (CommRingCat.of (L ⊗[k] A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

noncomputable abbrev affineStep (σ : L →ₐ[k] L) :
    Spec (CommRingCat.of (L ⊗[k] A)) ⟶ Spec (CommRingCat.of (L ⊗[k] A)) :=
  Spec.map (CommRingCat.ofHom (scalarTwist σ).toRingHom)

theorem affine_closed (σ : L →ₐ[k] L)
    (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (C : Set (Spec (CommRingCat.of (L ⊗[k] A)))) (hC : IsClosed C)
    (hstable : Set.MapsTo (affineStep (A := A) σ) C C) :
    ∃ D : Set (Spec (CommRingCat.of A)), C = affineProj k L A ⁻¹' D := by
  change Set (PrimeSpectrum (L ⊗[k] A)) at C
  let I := PrimeSpectrum.vanishingIdeal C
  have hI : ∀ t ∈ I, scalarTwist σ t ∈ I := by
    intro t ht
    simp only [I, PrimeSpectrum.vanishingIdeal, Ideal.mem_iInf] at ht ⊢
    intro x hx
    exact ht ((affineStep (A := A) σ) x) (hstable hx)
  let r : A →+* L ⊗[k] A := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨PrimeSpectrum.zeroLocus (Ideal.comap r I : Ideal A), ?_⟩
  have hh : PrimeSpectrum.zeroLocus (I : Set (L ⊗[k] A)) = C :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure C).trans hC.closure_eq
  apply Set.ext
  intro x
  change x ∈ C ↔ _
  rw [← hh]
  change x.asIdeal ≥ I ↔ (PrimeSpectrum.comap r x).asIdeal ≥ Ideal.comap r I
  rw [PrimeSpectrum.comap_asIdeal]
  change I ≤ x.asIdeal ↔ Ideal.comap r I ≤ Ideal.comap r x.asIdeal
  nth_rw 1 [tensor_ideal σ hfix I hI]
  exact Ideal.map_le_iff_le_comap

theorem affine_factor {R : CommRingCat.{u}} (σ : L →ₐ[k] L)
    (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (f : Spec (CommRingCat.of (L ⊗[k] A)) ⟶ Spec R)
    (hf : affineStep σ ≫ f = f) :
    ∃ g : Spec (CommRingCat.of A) ⟶ Spec R, affineProj k L A ≫ g = f := by
  classical
  let j : R ⟶ CommRingCat.of (L ⊗[k] A) := (Scheme.Spec.preimage f).unop
  have hj : Spec.map j = f := Scheme.Spec.map_preimage f
  have he : j ≫ CommRingCat.ofHom (scalarTwist σ).toRingHom = j := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    simpa [Scheme.Spec.map_comp, affineStep, hj] using hf
  let r : A →+* L ⊗[k] A := Algebra.TensorProduct.includeRight.toRingHom
  have hinj : Function.Injective r := tensor_includeRight_injective
  have h (x : R) : ∃ a : A, r a = j x := tensor_fixed σ hfix _ (congrArg (fun m => m x) he)
  choose g hg using h
  let g' : R →+* A :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one, map_one])
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hg, map_add r, hg, hg, map_add])
      map_mul' := fun a b => hinj (by rw [hg, map_mul r, hg, hg, map_mul]) }
  refine ⟨Spec.map (CommRingCat.ofHom g'), ?_⟩
  rw [← hj]
  change Scheme.Spec.map (CommRingCat.ofHom r).op ≫
    Scheme.Spec.map (CommRingCat.ofHom g').op = Scheme.Spec.map j.op
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  ext x
  exact hg x

end Affine
section Base

open Algebra TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

noncomputable abbrev fieldMap (k L : Type u) [Field k] [Field L] [Algebra k L] :=
  Spec.map (CommRingCat.ofHom (algebraMap k L))

noncomputable abbrev fieldStep (σ : L →ₐ[k] L) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

noncomputable abbrev Model {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :=
  pullback y (fieldMap k L)

noncomputable abbrev proj {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :
    Model (L := L) y ⟶ Y := pullback.fst y (fieldMap k L)

noncomputable abbrev baseProj {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :
    Model (L := L) y ⟶ Spec (CommRingCat.of L) := pullback.snd y (fieldMap k L)

theorem fieldStep_comp (σ : L →ₐ[k] L) :
    fieldStep σ ≫ fieldMap k L = fieldMap k L := by
  change Scheme.Spec.map (CommRingCat.ofHom σ.toRingHom).op ≫
    Scheme.Spec.map (CommRingCat.ofHom (algebraMap k L)).op = _
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  ext a
  exact σ.commutes a

noncomputable def modelStep {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) : Model (L := L) y ⟶ Model (L := L) y :=
  pullback.lift (proj y) (baseProj y ≫ fieldStep σ) (by
    rw [Category.assoc, fieldStep_comp, pullback.condition])

@[simp] theorem modelStep_proj {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) : modelStep y σ ≫ proj y = proj y := pullback.lift_fst _ _ _

@[simp] theorem modelStep_baseProj {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) : modelStep y σ ≫ baseProj y = baseProj y ≫ fieldStep σ := by
  exact pullback.lift_snd _ _ _

noncomputable def modelMap {U Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (i : U ⟶ Y) : Model (L := L) (i ≫ y) ⟶ Model (L := L) y :=
  pullback.lift (proj (i ≫ y) ≫ i) (baseProj (i ≫ y)) (by
    rw [Category.assoc, pullback.condition])

@[simp] theorem modelMap_proj {U Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (i : U ⟶ Y) : modelMap (L := L) y i ≫ proj y = proj (i ≫ y) ≫ i := by
  exact pullback.lift_fst _ _ _

@[simp] theorem modelMap_baseProj {U Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (i : U ⟶ Y) : modelMap (L := L) y i ≫ baseProj y = baseProj (i ≫ y) := by
  exact pullback.lift_snd _ _ _

theorem modelStep_natural {U Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (i : U ⟶ Y) (σ : L →ₐ[k] L) :
    modelStep (i ≫ y) σ ≫ modelMap y i = modelMap y i ≫ modelStep y σ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, modelMap_proj, modelStep_proj,
      ← Category.assoc (modelStep (i ≫ y) σ) (proj (i ≫ y))]
  · simp only [Category.assoc, modelMap_baseProj, modelStep_baseProj,
      ← Category.assoc (modelMap y i) (baseProj y)]

theorem modelMap_isPullback {U Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (i : U ⟶ Y) : IsPullback (modelMap (L := L) y i) (proj (i ≫ y)) (proj y) i := by
  apply IsPullback.flip
  apply IsPullback.of_bot (v₁₁ := modelMap y i) (v₁₂ := i)
    _ (modelMap_proj y i).symm (IsPullback.of_hasPullback y (fieldMap k L))
  simpa only [modelMap_baseProj] using IsPullback.of_hasPullback (i ≫ y) (fieldMap k L)

variable {A : Type u} [CommRing A] [Algebra k A]

noncomputable abbrev ringBase (k A : Type u) [Field k] [CommRing A] [Algebra k A] :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

noncomputable def affineModelIso :
    Spec (CommRingCat.of (L ⊗[k] A)) ≅ Model (L := L) (ringBase k A) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k L A)).flip.isoPullback

@[simp] theorem affineModelIso_proj :
    (affineModelIso (k := k) (L := L) (A := A)).hom ≫ proj (ringBase k A) =
      affineProj k L A :=
  IsPullback.isoPullback_hom_fst _

@[simp] theorem affineModelIso_baseProj :
    (affineModelIso (k := k) (L := L) (A := A)).hom ≫ baseProj (ringBase k A) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
  IsPullback.isoPullback_hom_snd _

theorem affineModelIso_step (σ : L →ₐ[k] L) :
    (affineModelIso (k := k) (A := A)).hom ≫ modelStep (ringBase k A) σ =
      affineStep σ ≫ (affineModelIso (k := k) (L := L) (A := A)).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, modelStep_proj, affineModelIso_proj]
    change Scheme.Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom).op =
      Scheme.Spec.map (CommRingCat.ofHom (scalarTwist σ (A := A)).toRingHom).op ≫
      Scheme.Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom).op
    rw [← Functor.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    ext a
    change 1 ⊗ₜ[k] a = scalarTwist σ (1 ⊗ₜ[k] a)
    simp [scalarTwist]
  · simp only [Category.assoc, modelStep_baseProj, affineModelIso_baseProj,
      ← Category.assoc (affineModelIso (k := k) (L := L) (A := A)).hom (baseProj (ringBase k A))]
    let l := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[k] A)
    change Scheme.Spec.map l.op ≫ Scheme.Spec.map (CommRingCat.ofHom σ.toRingHom).op =
      Scheme.Spec.map (CommRingCat.ofHom (scalarTwist σ (A := A)).toRingHom).op ≫
      Scheme.Spec.map l.op
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1

end Base
section Descent

open Algebra TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem fieldMap_ff : Flat (fieldMap k L) ∧ Surjective (fieldMap k L) :=
  (flat_and_surjective_SpecMap_iff _).2 (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)

instance modelProj_flat {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :
    Flat (proj (L := L) y) :=
  MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback y (fieldMap k L)).flip fieldMap_ff.1

instance modelProj_surjective {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :
    Surjective (proj (L := L) y) :=
  MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback y (fieldMap k L)).flip fieldMap_ff.2

instance modelProj_qc {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) :
    QuasiCompact (proj (L := L) y) :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback y (fieldMap k L)).flip inferInstance

theorem spec_model_closed {R : CommRingCat.{u}} (y : Spec R ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (C : Set (Model (L := L) y)) (hC : IsClosed C)
    (hstable : Set.MapsTo (modelStep y σ) C C) :
    ∃ D : Set (Spec R), C = proj y ⁻¹' D := by
  obtain ⟨a, ha⟩ : ∃ a : CommRingCat.of k ⟶ R, Spec.map a = y :=
    ⟨(Scheme.Spec.preimage y).unop, Scheme.Spec.map_preimage y⟩
  subst y
  letI : Algebra k R := a.hom.toAlgebra
  change ∃ D : Set (Spec R), C = proj (L := L) (ringBase k R) ⁻¹' D
  let e := affineModelIso (k := k) (L := L) (A := R)
  have he (x : Spec (CommRingCat.of (L ⊗[k] R))) :
      e.hom (affineStep σ x) = modelStep (ringBase k R) σ (e.hom x) :=
    congrArg (fun f => f x) (affineModelIso_step (A := R) σ).symm
  obtain ⟨D, hD⟩ := affine_closed σ hfix (e.hom ⁻¹' C) (hC.preimage e.hom.continuous)
    (fun x hx => by
      change e.hom (affineStep σ x) ∈ C
      rw [he]
      exact hstable hx)
  refine ⟨D, ?_⟩
  ext x
  have hh := Set.ext_iff.mp hD (e.inv x)
  have hi : e.hom (e.inv x) = x := by
    change (e.inv ≫ e.hom) x = x
    simp
  have hπ : affineProj k L R (e.inv x) = proj (ringBase k R) x := by
    rw [← affineModelIso_proj (k := k) (L := L) (A := R), Scheme.Hom.comp_apply]
    exact congrArg (proj (L := L) (ringBase k R)) hi
  simpa only [Set.mem_preimage, hi, hπ] using hh

theorem spec_model_factor {R T : CommRingCat.{u}} (y : Spec R ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (f : Model (L := L) y ⟶ Spec T) (hf : modelStep y σ ≫ f = f) :
    ∃ g : Spec R ⟶ Spec T, proj y ≫ g = f := by
  obtain ⟨a, ha⟩ : ∃ a : CommRingCat.of k ⟶ R, Spec.map a = y :=
    ⟨(Scheme.Spec.preimage y).unop, Scheme.Spec.map_preimage y⟩
  subst y
  letI : Algebra k R := a.hom.toAlgebra
  change Model (L := L) (ringBase k R) ⟶ Spec T at f
  change modelStep (ringBase k R) σ ≫ f = f at hf
  change ∃ g : Spec R ⟶ Spec T, proj (L := L) (ringBase k R) ≫ g = f
  let e := affineModelIso (k := k) (L := L) (A := R)
  have h : affineStep σ ≫ (e.hom ≫ f) = e.hom ≫ f := by
    rw [← Category.assoc, ← affineModelIso_step, Category.assoc, hf]
  obtain ⟨g, hg⟩ := affine_factor σ hfix (e.hom ≫ f) h
  refine ⟨g, (cancel_epi e.hom).mp ?_⟩
  rw [← Category.assoc, affineModelIso_proj, hg]

theorem model_closed_fiber {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (C : Set (Model (L := L) y)) (hC : IsClosed C)
    (hstable : Set.MapsTo (modelStep y σ) C C)
    {x x' : Model (L := L) y} (hxx' : proj y x = proj y x') : x ∈ C ↔ x' ∈ C := by
  let 𝒰 := Y.affineCover
  let i := 𝒰.f (𝒰.idx (proj y x))
  obtain ⟨v, hv⟩ := 𝒰.covers (proj y x)
  have pb := modelMap_isPullback (L := L) y i
  obtain ⟨z, hz, hzv⟩ := Scheme.exists_preimage_of_isPullback pb x v hv.symm
  obtain ⟨z', hz', hzv'⟩ := Scheme.exists_preimage_of_isPullback pb x' v (hxx'.symm.trans hv.symm)
  have hs : Set.MapsTo (modelStep (i ≫ y) σ) (modelMap y i ⁻¹' C) (modelMap y i ⁻¹' C) := by
    intro w hw
    have hh := congrArg (fun f => f w) (modelStep_natural y i σ)
    change modelMap y i (modelStep (i ≫ y) σ w) ∈ C
    rw [show modelMap y i (modelStep (i ≫ y) σ w) = modelStep y σ (modelMap y i w) from hh]
    exact hstable hw
  obtain ⟨D, hD⟩ := spec_model_closed (i ≫ y) σ hfix _
    (hC.preimage (modelMap y i).continuous) hs
  have h₁ := Set.ext_iff.mp hD z
  have h₂ := Set.ext_iff.mp hD z'
  change modelMap y i z ∈ C ↔ proj (i ≫ y) z ∈ D at h₁
  change modelMap y i z' ∈ C ↔ proj (i ≫ y) z' ∈ D at h₂
  rw [hz, hzv] at h₁
  rw [hz', hzv'] at h₂
  exact h₁.trans h₂.symm

theorem model_open {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (O : Set (Model (L := L) y)) (hO : IsOpen O)
    (hs : ∀ x, modelStep y σ x ∈ O ↔ x ∈ O) :
    ∃ V : Y.Opens, proj y ⁻¹' (V : Set Y) = O := by
  let C := Oᶜ
  let D := proj y '' C
  have hC : IsClosed C := hO.isClosed_compl
  have hstable : Set.MapsTo (modelStep y σ) C C := fun x hx h => hx ((hs x).mp h)
  have hD : proj y ⁻¹' D = C := by
    ext x
    constructor
    · rintro ⟨x', hx', hxx'⟩
      exact (model_closed_fiber y σ hfix C hC hstable hxx').mp hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  have he : proj y ⁻¹' Dᶜ = O := by
    change (proj y ⁻¹' D)ᶜ = O
    rw [hD, compl_compl]
  have hq := Flat.isQuotientMap_of_surjective (proj (L := L) y)
  have hOD : IsOpen Dᶜ := by
    have hp : IsOpen (proj y ⁻¹' Dᶜ) := he ▸ hO
    exact hq.isCoinducing.isOpen_preimage.mp hp
  exact ⟨⟨Dᶜ, hOD⟩, he⟩

theorem range_open {U Y : Scheme.{u}} (i : U ⟶ Y) [IsOpenImmersion i] :
    IsOpen (Set.range i) := by
  simpa using i.isOpenMap Set.univ isOpen_univ

set_option maxHeartbeats 600000 in
theorem model_desc {Y W : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (f : Model (L := L) y ⟶ W) (hf : modelStep y σ ≫ f = f) :
    ∃ g : Y ⟶ W, proj y ≫ g = f := by
  -- Local affine factorizations give equality on the two projections of the kernel pair.
  have hrel : ∀ {T : Scheme.{u}} (r₁ r₂ : T ⟶ Model (L := L) y),
      r₁ ≫ proj y = r₂ ≫ proj y → r₁ ≫ f = r₂ ≫ f := by
    intro T r₁ r₂ hr
    apply Scheme.hom_ext_of_forall
    intro x
    let j := W.affineCover.f (W.affineCover.idx (f (r₁ x)))
    have hx : f (r₁ x) ∈ Set.range j := W.affineCover.covers _
    obtain ⟨V, hV⟩ := model_open y σ hfix (f ⁻¹' Set.range j)
      ((range_open j).preimage f.continuous) (fun z => by
        change (modelStep y σ ≫ f) z ∈ Set.range j ↔ _
        rw [hf]
        rfl)
    let v : V := ⟨proj y (r₁ x), by
      change r₁ x ∈ proj y ⁻¹' (V : Set Y)
      rw [hV]
      exact hx⟩
    let i₀ := V.toScheme.affineCover.f (V.toScheme.affineCover.idx v)
    let i := i₀ ≫ V.ι
    have hi : proj y (r₁ x) ∈ Set.range i := by
      obtain ⟨a, ha⟩ := V.toScheme.affineCover.covers v
      exact ⟨a, congrArg V.ι ha⟩
    have hRange : Set.range (modelMap y i ≫ f) ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      change modelMap y i z ∈ f ⁻¹' Set.range j
      rw [← hV]
      change (modelMap y i ≫ proj y) z ∈ V
      rw [modelMap_proj]
      exact (i₀ (proj (i ≫ y) z)).property
    let fe := IsOpenImmersion.lift j (modelMap y i ≫ f) hRange
    have hfe : fe ≫ j = modelMap y i ≫ f := IsOpenImmersion.lift_fac _ _ _
    have hfe' : modelStep (i ≫ y) σ ≫ fe = fe := by
      apply (cancel_mono j).mp
      calc
        (modelStep (i ≫ y) σ ≫ fe) ≫ j = modelStep (i ≫ y) σ ≫ (modelMap y i ≫ f) :=
          (Category.assoc _ _ _).trans (congrArg (fun m => modelStep (i ≫ y) σ ≫ m) hfe)
        _ = modelMap y i ≫ (modelStep y σ ≫ f) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (fun m => m ≫ f) (modelStep_natural y i σ)).trans (Category.assoc _ _ _))
        _ = fe ≫ j := (congrArg (fun m => modelMap y i ≫ m) hf).trans hfe.symm
    obtain ⟨g, hg⟩ := spec_model_factor (i ≫ y) σ hfix fe hfe'
    have hfg : modelMap y i ≫ f = proj (i ≫ y) ≫ g ≫ j := by
      exact hfe.symm.trans ((congrArg (fun m => m ≫ j) hg.symm).trans (Category.assoc _ _ _))
    let J : Y.Opens := ⟨Set.range i, range_open i⟩
    let U := (r₁ ≫ proj y) ⁻¹ᵁ J
    refine ⟨U, hi, ?_⟩
    let a₁ := U.ι ≫ r₁
    let a₂ := U.ι ≫ r₂
    have ha : a₁ ≫ proj y = a₂ ≫ proj y := by
      simp only [a₁, a₂, Category.assoc, hr]
    let b := IsOpenImmersion.lift i (a₁ ≫ proj y) (by
      rintro _ ⟨z, rfl⟩
      exact z.property)
    have hb : b ≫ i = a₁ ≫ proj y := IsOpenImmersion.lift_fac _ _ _
    have pb := modelMap_isPullback (L := L) y i
    have fac (a : U.toScheme ⟶ Model (L := L) y) (h : a ≫ proj y = b ≫ i) :
        a ≫ f = b ≫ g ≫ j := by
      let l := pb.lift a b h
      have hl₁ : l ≫ modelMap y i = a := pb.lift_fst a b h
      have hl₂ : l ≫ proj (i ≫ y) = b := pb.lift_snd a b h
      calc
        a ≫ f = l ≫ modelMap y i ≫ f :=
          (congrArg (fun m => m ≫ f) hl₁.symm).trans (Category.assoc _ _ _)
        _ = l ≫ proj (i ≫ y) ≫ g ≫ j := congrArg (fun m => l ≫ m) hfg
        _ = b ≫ g ≫ j :=
          (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ g ≫ j) hl₂)
    simpa only [a₁, a₂, Category.assoc] using (fac a₁ hb.symm).trans (fac a₂ (ha.symm.trans hb.symm)).symm
  exact ⟨EffectiveEpi.desc (proj y) f hrel, EffectiveEpi.fac (proj y) f hrel⟩

end Descent
section Comparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem transported_desc {Y X W : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    (σ : L →ₐ[k] L) (hfix : ∀ l, σ l = l → l ∈ Set.range (algebraMap k L))
    (e : Model (L := L) y ≅ X) (x : X ⟶ Spec (CommRingCat.of L))
    (he : e.inv ≫ baseProj y = x) (φ : X ⟶ X)
    (hφ₁ : φ ≫ (e.inv ≫ proj y) = e.inv ≫ proj y)
    (hφ₂ : φ ≫ x = x ≫ fieldStep σ)
    (f : X ⟶ W) (hf : φ ≫ f = f) :
    ∃ g : Y ⟶ W, (e.inv ≫ proj y) ≫ g = f := by
  have hc : (e.hom ≫ φ) ≫ e.inv = modelStep y σ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, modelStep_proj]
      change e.hom ≫ (φ ≫ (e.inv ≫ proj y)) = proj y
      rw [hφ₁, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · simp only [Category.assoc, modelStep_baseProj]
      rw [he, hφ₂]
      have hbase : e.hom ≫ x = baseProj y := by
        rw [← he, Iso.hom_inv_id_assoc]
      rw [← Category.assoc e.hom x (fieldStep σ), hbase]
  have h : modelStep y σ ≫ (e.hom ≫ f) = e.hom ≫ f := by
    rw [← hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hf]
  obtain ⟨g, hg⟩ := model_desc y σ hfix (e.hom ≫ f) h
  exact ⟨g, by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩

theorem finiteField_fixed (k L : Type u) [Field k] [Fintype k] [Field L] [Algebra k L]
    (hcard : 1 < Fintype.card k) (x : L) (hx : x ^ Fintype.card k = x) :
    x ∈ Set.range (algebraMap k L) := by
  let P : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
  have hd : P.natDegree = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq k hcard
  have hn : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd
    omega
  have hs : Set.range (algebraMap k L) ⊆ P.rootSet L := by
    rintro _ ⟨a, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨hn, ?_⟩
    simp only [P, map_sub, map_pow, Polynomial.aeval_X]
    rw [← map_pow, FiniteField.pow_card, sub_self]
  have hncard : (P.rootSet L).ncard ≤ (Set.range (algebraMap k L)).ncard := by
    rw [Set.ncard_range_of_injective (algebraMap k L).injective, Nat.card_eq_fintype_card, ← hd]
    exact Polynomial.ncard_rootSet_le P L
  rw [Set.eq_of_subset_of_ncard_le hs hncard]
  exact Polynomial.mem_rootSet.mpr ⟨hn, by simp [P, hx]⟩

end Comparison
end OMA.Mo425950

open OMA.S_mo_425950 OMA.Mo425950 AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_425950.main := by
  intro p hp Y Z X eY eZ ⟨φ, hY, hZ⟩
  let k := ULift (ZMod p)
  let L := AlgebraicClosure k
  let σ : L →ₐ[k] L := (FiniteField.frobeniusAlgEquivOfAlgebraic k L).toAlgHom
  have hpCard : Fintype.card k = p := (Fintype.card_ulift (ZMod p)).trans (ZMod.card p)
  have σ_apply (a : L) : σ a = a ^ Fintype.card k :=
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply k L a
  have hfix (a : L) (ha : σ a = a) : a ∈ Set.range (algebraMap k L) :=
    finiteField_fixed k L (by simpa only [hpCard] using hp.out.one_lt) a ((σ_apply a).symm.trans ha)
  have hs : fieldStep σ = closureFrobenius p := by
    change Scheme.Spec.map (CommRingCat.ofHom σ.toRingHom).op =
      Scheme.Spec.map (CommRingCat.ofHom (frobenius L p)).op
    congr 1
    apply Quiver.Hom.unop_inj
    ext a
    change σ a = a ^ p
    rw [σ_apply, hpCard]
  let iY : Model (L := L) Y.hom ≅ X.left := (Over.forget (closureSpec p)).mapIso eY
  let iZ : Model (L := L) Z.hom ≅ X.left := (Over.forget (closureSpec p)).mapIso eZ
  let πY := iY.inv ≫ proj (L := L) Y.hom
  let πZ := iZ.inv ≫ proj (L := L) Z.hom
  have hY₀ : iY.inv ≫ baseProj (L := L) Y.hom = X.hom := eY.inv.w
  have hZ₀ : iZ.inv ≫ baseProj (L := L) Z.hom = X.hom := eZ.inv.w
  have hY₁ : φ ≫ πY = πY := hY.1
  have hZ₁ : φ ≫ πZ = πZ := hZ.1
  have hφ : φ ≫ X.hom = X.hom ≫ fieldStep σ := hs.symm ▸ hY.2
  obtain ⟨f, hf⟩ : ∃ f : Y.left ⟶ Z.left, πY ≫ f = πZ :=
    transported_desc Y.hom σ hfix iY X.hom hY₀ φ hY₁ hφ πZ hZ₁
  obtain ⟨g, hg⟩ : ∃ g : Z.left ⟶ Y.left, πZ ≫ g = πY :=
    transported_desc Z.hom σ hfix iZ X.hom hZ₀ φ hZ₁ hφ πY hY₁
  have : Epi (proj (L := L) Y.hom) := Flat.epi_of_flat_of_surjective _
  have : Epi (proj (L := L) Z.hom) := Flat.epi_of_flat_of_surjective _
  have : Epi πY := by dsimp only [πY]; infer_instance
  have : Epi πZ := by dsimp only [πZ]; infer_instance
  have hYbase : πY ≫ Y.hom = X.hom ≫ fieldMap k L := by
    change (iY.inv ≫ proj (L := L) Y.hom) ≫ Y.hom = _
    rw [Category.assoc, show proj (L := L) Y.hom ≫ Y.hom =
      baseProj (L := L) Y.hom ≫ fieldMap k L from pullback.condition, ← Category.assoc, hY₀]
  have hZbase : πZ ≫ Z.hom = X.hom ≫ fieldMap k L := by
    change (iZ.inv ≫ proj (L := L) Z.hom) ≫ Z.hom = _
    rw [Category.assoc, show proj (L := L) Z.hom ≫ Z.hom =
      baseProj (L := L) Z.hom ≫ fieldMap k L from pullback.condition, ← Category.assoc, hZ₀]
  refine ⟨Over.isoMk ⟨f, g, ?_, ?_⟩ ?_⟩
  · apply (cancel_epi πY).mp
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · apply (cancel_epi πZ).mp
    rw [← Category.assoc, hg, hf, Category.comp_id]
  · apply (cancel_epi πY).mp
    rw [← Category.assoc, hf, hYbase, hZbase]
