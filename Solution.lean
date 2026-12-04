module

public import OriginalClaim

@[expose] public section

-- sprint: S75

-- Adapted from the earlier LeftToSolve factory proof attempt for this problem.

open AlgebraicGeometry CategoryTheory
open Polynomial

universe u

namespace OMA.Mo325296

instance : IsDomain (ULift.{u} ℤ) :=
  Function.Injective.isDomain (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ)
    ULift.ringEquiv.injective

def cusp : Subring (Polynomial (ULift.{u} ℤ)) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by
    change (1 : Polynomial (ULift ℤ)).coeff 1 = 0
    rw [Polynomial.coeff_one]
    decide
  add_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    simp [hp, hq]
  neg_mem' := by
    intro p hp
    change p.coeff 1 = 0 at hp
    simp [hp]
  mul_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p * q).coeff 1 = 0
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, hp, hq]

instance : IsDomain ↥cusp.{u} :=
  Function.Injective.isDomain cusp.subtype Subtype.val_injective

noncomputable def square : cusp.{u} := ⟨X ^ 2, by
  change ((X : Polynomial (ULift ℤ)) ^ 2).coeff 1 = 0
  simp [Polynomial.coeff_X_pow]⟩
noncomputable def cube : cusp.{u} := ⟨X ^ 3, by
  change ((X : Polynomial (ULift ℤ)) ^ 3).coeff 1 = 0
  simp [Polynomial.coeff_X_pow]⟩

theorem cusp_syzygy (a b : cusp.{u}) (h : square * a + cube * b = 0) :
    (a : Polynomial (ULift.{u} ℤ)).coeff 0 = 0 ∧
    (b : Polynomial (ULift.{u} ℤ)).coeff 0 = 0 := by
  have he : X ^ 2 * ((a : Polynomial (ULift.{u} ℤ)) + X * (b : Polynomial (ULift.{u} ℤ))) = 0 := by
    simpa [square, cube, mul_add, pow_succ, mul_assoc] using congrArg Subtype.val h
  have ha : (a : Polynomial (ULift.{u} ℤ)) + X * (b : Polynomial (ULift.{u} ℤ)) = 0 :=
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero)
  have hc := congrArg (fun p : Polynomial (ULift.{u} ℤ) => p.coeff 0) ha
  have hd := congrArg (fun p : Polynomial (ULift.{u} ℤ) => p.coeff 1) ha
  have hca : (a : Polynomial (ULift.{u} ℤ)).coeff 1 = 0 := a.property
  exact ⟨by simpa using hc, by simpa [hca, Polynomial.coeff_X_mul] using hd⟩

theorem coeff_two_mul (a b : cusp.{u})
    (ha : (a : Polynomial (ULift.{u} ℤ)).coeff 0 = 0)
    (hb : (b : Polynomial (ULift.{u} ℤ)).coeff 0 = 0) :
    ((a * b : cusp.{u}) : Polynomial (ULift.{u} ℤ)).coeff 2 = 0 := by
  have ha' : (a : Polynomial (ULift.{u} ℤ)).coeff 1 = 0 := a.property
  have hb' : (b : Polynomial (ULift.{u} ℤ)).coeff 1 = 0 := b.property
  change ((a : Polynomial (ULift.{u} ℤ)) * (b : Polynomial (ULift.{u} ℤ))).coeff 2 = 0
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, ha, hb, ha', hb']

theorem not_flat_of_cusp_relation {M : Type u} [AddCommGroup M] [Module ↥cusp.{u} M]
    (π : M →ₗ[↥cusp.{u}] ↥cusp.{u})
    (hπ : ∀ v, (π v : Polynomial (ULift.{u} ℤ)).coeff 0 = 0)
    (x y : M) (hy : π y = -square) (hxy : square • x + cube • y = 0) :
    ¬ Module.Flat ↥cusp.{u} M := by
  intro hf
  let f : Fin 2 → ↥cusp.{u} := ![square, cube]
  let v : Fin 2 → M := ![x, y]
  have hv : ∑ i, f i • v i = 0 := by
    simpa [f, v, Fin.sum_univ_two] using hxy
  obtain ⟨k, a, z, hz, ha⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp hf hv
  have h0 (j : Fin k) : ((a 1 j : cusp.{u}) : Polynomial (ULift.{u} ℤ)).coeff 0 = 0 := by
    have hh : square * a 0 j + cube * a 1 j = 0 := by
      simpa [f, Fin.sum_univ_two] using ha j
    exact (cusp_syzygy _ _ hh).2
  let c : ↥cusp.{u} →+ ULift.{u} ℤ :=
    (Polynomial.lcoeff (ULift.{u} ℤ) 2).toAddMonoidHom.comp cusp.subtype.toAddMonoidHom
  have h := congrArg (fun m => c (π m)) (hz (1 : Fin 2))
  change c (π y) = c (π (∑ j, a 1 j • z j)) at h
  rw [hy, map_sum, map_sum] at h
  have hterm (j : Fin k) : c (π (a 1 j • z j)) = 0 := by
    rw [map_smul]
    exact coeff_two_mul _ _ (h0 j) (hπ _)
  simp only [hterm, Finset.sum_const_zero] at h
  have hneg : c (-square) = -1 := by
    change ((-(X : Polynomial (ULift ℤ)) ^ 2).coeff 2) = -1
    simp [Polynomial.coeff_X_pow]
  rw [hneg, neg_eq_zero] at h
  exact one_ne_zero h

open LaurentPolynomial CategoryTheory.Limits

abbrev Thick (A : Type u) [CommRing A] := TrivSqZeroExt A (A × A × A)

def thickPack {A : Type u} [CommRing A] (x y z w : A) : Thick A := ⟨x, y, z, w⟩

@[simp] theorem thickPack_fst {A : Type u} [CommRing A] (x y z w : A) :
    (thickPack x y z w).fst = x := rfl

@[simp] theorem thickPack_snd {A : Type u} [CommRing A] (x y z w : A) :
    (thickPack x y z w).snd = (y, z, w) := rfl

def thickMap {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) (p q r : B) : Thick A →+* Thick B where
  toFun a := thickPack (g a.fst) (p * g a.snd.1 + q * g a.snd.2.1 + r * g a.snd.2.2)
    (g a.snd.2.1) (g a.snd.2.2)
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_add]
    · apply Prod.ext
      · simp [TrivSqZeroExt.snd_add]
        ring
      · apply Prod.ext <;> simp [TrivSqZeroExt.snd_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul]
    · apply Prod.ext
      · simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
        ring
      · apply Prod.ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul] <;> ring

variable {R : Type u} [CommRing R]

noncomputable def overlapIn : Thick (Polynomial R) →+* Thick (LaurentPolynomial R) :=
  thickMap Polynomial.toLaurent 1 0 0

noncomputable def overlapSwap (a b : R) : Thick (LaurentPolynomial R) →+* Thick (LaurentPolynomial R) :=
  thickMap LaurentPolynomial.invert.toRingHom (-T (-2)) (T (-1) * LaurentPolynomial.C a) (T (-1) * LaurentPolynomial.C b)

theorem overlapSwap_involutive (a b : R) : Function.Involutive (overlapSwap a b) := by
  intro x
  apply TrivSqZeroExt.ext
  · exact LaurentPolynomial.involutive_invert x.fst
  · apply Prod.ext
    · change -(T (-2) : LaurentPolynomial R) *
          invert (-(T (-2) : LaurentPolynomial R) * invert x.snd.1 +
            T (-1) * LaurentPolynomial.C a * invert x.snd.2.1 + T (-1) * LaurentPolynomial.C b * invert x.snd.2.2) +
          T (-1) * LaurentPolynomial.C a * invert (invert x.snd.2.1) +
          T (-1) * LaurentPolynomial.C b * invert (invert x.snd.2.2) = x.snd.1
      have hinv (y : LaurentPolynomial R) : invert (invert y) = y := involutive_invert y
      simp only [map_add, map_mul, map_neg, invert_T, invert_C, hinv]
      have h₂ : (T (-2) * T (-(-2)) : LaurentPolynomial R) = 1 := by
        rw [← T_add]
        norm_num
      have h₁ : (T (-2) * T (-(-1)) : LaurentPolynomial R) = T (-1) := by
        rw [← T_add]
        norm_num
      linear_combination x.snd.1 * h₂ - C a * x.snd.2.1 * h₁ - C b * x.snd.2.2 * h₁
    · exact Prod.ext (LaurentPolynomial.involutive_invert _) (LaurentPolynomial.involutive_invert _)

noncomputable def overlapEquiv (a b : R) : Thick (LaurentPolynomial R) ≃+* Thick (LaurentPolynomial R) :=
  RingEquiv.ofBijective (overlapSwap a b)
    ⟨(overlapSwap_involutive a b).injective, (overlapSwap_involutive a b).surjective⟩

noncomputable def chartScalar : R →+* Thick (Polynomial R) :=
  (TrivSqZeroExt.inlHom _ _).comp Polynomial.C

noncomputable def chartVar : Thick (Polynomial R) := TrivSqZeroExt.inl Polynomial.X

theorem overlapIn_injective :
    Function.Injective (overlapIn (R := R)) := by
  have hi : Function.Injective (Polynomial.toLaurent (R := R)) :=
    LaurentPolynomial.leftInverse_trunc_toLaurent.injective
  intro x y h
  apply TrivSqZeroExt.ext
  · exact hi (congrArg TrivSqZeroExt.fst h)
  · apply Prod.ext
    · apply hi
      simpa [overlapIn, thickMap] using congrArg (fun z => z.snd.1) h
    · apply Prod.ext
      · exact hi (congrArg (fun z => z.snd.2.1) h)
      · exact hi (congrArg (fun z => z.snd.2.2) h)

noncomputable instance overlapAlgebra :
    Algebra (Thick (Polynomial R)) (Thick (LaurentPolynomial R)) :=
  overlapIn.toAlgebra

theorem overlap_localization :
    IsLocalization.Away (chartVar (R := R)) (Thick (LaurentPolynomial R)) := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (overlapIn ((chartVar (R := R)) ^ n))
    rw [map_pow]
    apply IsUnit.pow
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    exact IsLocalization.map_units (LaurentPolynomial R) (⟨Polynomial.X, 1, pow_one _⟩ : Submonoid.powers (Polynomial.X : Polynomial R))
  · intro z
    let P := Submonoid.powers (Polynomial.X : Polynomial R)
    have hsurj (c : LaurentPolynomial R) :
        ∃ (p : Polynomial R) (n : ℕ), c * Polynomial.toLaurent (Polynomial.X ^ n) =
          Polynomial.toLaurent p := by
      obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj P c
      obtain ⟨n, hn⟩ := q.property
      change c * Polynomial.toLaurent (q : Polynomial R) = Polynomial.toLaurent p at h
      rw [← hn] at h
      exact ⟨p, n, h⟩
    obtain ⟨p₀, n₀, h₀⟩ := hsurj z.fst
    obtain ⟨p₁, n₁, h₁⟩ := hsurj z.snd.1
    obtain ⟨p₂, n₂, h₂⟩ := hsurj z.snd.2.1
    obtain ⟨p₃, n₃, h₃⟩ := hsurj z.snd.2.2
    let n := n₀ + n₁ + n₂ + n₃
    let den (m : ℕ) := (Polynomial.X : Polynomial R) ^ (n - m)
    have hall (m : ℕ) (hm : m ≤ n) (c : LaurentPolynomial R) (p : Polynomial R)
        (h : c * Polynomial.toLaurent (Polynomial.X ^ m) = Polynomial.toLaurent p) :
        c * Polynomial.toLaurent (Polynomial.X ^ n) = Polynomial.toLaurent (p * den m) := by
      rw [map_mul, ← h, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hm]
    let y := thickPack (p₀ * den n₀) (p₁ * den n₁) (p₂ * den n₂) (p₃ * den n₃)
    refine ⟨(y, ⟨chartVar ^ n, n, rfl⟩), ?_⟩
    change z * overlapIn ((TrivSqZeroExt.inlHom (Polynomial R) _) Polynomial.X ^ n) = overlapIn y
    rw [← map_pow]
    change z * overlapIn (TrivSqZeroExt.inl (Polynomial.X ^ n)) = overlapIn y
    have hi (p : Polynomial R) :
        overlapIn (TrivSqZeroExt.inl p) = TrivSqZeroExt.inl (Polynomial.toLaurent p) := by
      apply TrivSqZeroExt.ext
      · rfl
      · simp [overlapIn, thickMap]
    rw [hi]
    apply TrivSqZeroExt.ext
    · simpa [y, overlapIn, thickMap, TrivSqZeroExt.fst_mul] using hall n₀ (by dsimp [n]; omega) z.fst p₀ h₀
    · apply Prod.ext
      · simpa [y, overlapIn, thickMap, TrivSqZeroExt.snd_mul, smul_eq_mul] using
          (mul_comm (Polynomial.toLaurent (Polynomial.X ^ n)) z.snd.1).trans
            (hall n₁ (by dsimp [n]; omega) z.snd.1 p₁ h₁)
      · apply Prod.ext
        · simpa [y, overlapIn, thickMap, TrivSqZeroExt.snd_mul, smul_eq_mul] using
            (mul_comm (Polynomial.toLaurent (Polynomial.X ^ n)) z.snd.2.1).trans
              (hall n₂ (by dsimp [n]; omega) z.snd.2.1 p₂ h₂)
        · simpa [y, overlapIn, thickMap, TrivSqZeroExt.snd_mul, smul_eq_mul] using
            (mul_comm (Polynomial.toLaurent (Polynomial.X ^ n)) z.snd.2.2).trans
              (hall n₃ (by dsimp [n]; omega) z.snd.2.2 p₃ h₃)
  · intro x y h
    exact ⟨1, by simpa using overlapIn_injective h⟩

noncomputable def chartOpen : Spec (CommRingCat.of (Thick (LaurentPolynomial R))) ⟶
    Spec (CommRingCat.of (Thick (Polynomial R))) :=
  Spec.map (CommRingCat.ofHom overlapIn)

instance : IsOpenImmersion (chartOpen (R := R)) := by
  letI := overlap_localization (R := R)
  let e := IsLocalization.algEquiv (Submonoid.powers (chartVar (R := R)))
    (Localization.Away (chartVar (R := R))) (Thick (LaurentPolynomial R))
  let E : CommRingCat.of (Localization.Away (chartVar (R := R))) ≅
      CommRingCat.of (Thick (LaurentPolynomial R)) := e.toRingEquiv.toCommRingCatIso
  have he : CommRingCat.ofHom (overlapIn (R := R)) =
      CommRingCat.ofHom (algebraMap (Thick (Polynomial R)) (Localization.Away (chartVar (R := R)))) ≫
        E.hom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (e.commutes x).symm
  unfold chartOpen
  rw [he, Spec.map_comp]
  letI := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Thick (Polynomial R))) (chartVar (R := R))
  infer_instance

noncomputable def chartOpenOther (a b : R) :
    Spec (CommRingCat.of (Thick (LaurentPolynomial R))) ⟶
      Spec (CommRingCat.of (Thick (Polynomial R))) :=
  Spec.map (overlapEquiv a b).toCommRingCatIso.hom ≫ chartOpen

instance (a b : R) : IsOpenImmersion (chartOpenOther a b) := by
  unfold chartOpenOther
  infer_instance

abbrev chartIntersection (U W : Scheme.{u}) : Bool → Bool → Scheme.{u}
  | false, false | true, true => U
  | false, true | true, false => W

abbrev chartInclusion {U W : Scheme.{u}} (g₀ g₁ : W ⟶ U) :
    (i j : Bool) → chartIntersection U W i j ⟶ U
  | false, false | true, true => 𝟙 U
  | false, true => g₀
  | true, false => g₁

abbrev chartTransposition (U W : Scheme.{u}) :
    (i j : Bool) → chartIntersection U W i j ⟶ chartIntersection U W j i
  | false, false | true, true => 𝟙 U
  | false, true | true, false => 𝟙 W

instance {U W : Scheme.{u}} (g₀ g₁ : W ⟶ U) [IsOpenImmersion g₀] [IsOpenImmersion g₁]
    (i j : Bool) : IsOpenImmersion (chartInclusion g₀ g₁ i j) := by
  cases i <;> cases j <;> dsimp [chartInclusion] <;> infer_instance

noncomputable def chartTriple {U W : Scheme.{u}} (g₀ g₁ : W ⟶ U)
    (i j k : Bool) :
    pullback (chartInclusion g₀ g₁ i j) (chartInclusion g₀ g₁ i k) ⟶
      pullback (chartInclusion g₀ g₁ j k) (chartInclusion g₀ g₁ j i) := by
  cases i <;> cases j <;> cases k
  · exact 𝟙 _
  · exact pullback.lift (pullback.snd (𝟙 U) g₀) (pullback.fst (𝟙 U) g₀)
      (pullback.condition (f := 𝟙 U) (g := g₀)).symm
  · exact pullback.lift (pullback.fst g₀ (𝟙 U)) (pullback.fst g₀ (𝟙 U)) rfl
  · exact pullback.lift (pullback.fst g₀ g₀ ≫ g₁) (pullback.fst g₀ g₀) (Category.comp_id _)
  · exact pullback.lift (pullback.fst g₁ g₁ ≫ g₀) (pullback.fst g₁ g₁) (Category.comp_id _)
  · exact pullback.lift (pullback.fst g₁ (𝟙 U)) (pullback.fst g₁ (𝟙 U)) rfl
  · exact pullback.lift (pullback.snd (𝟙 U) g₁) (pullback.fst (𝟙 U) g₁)
      (pullback.condition (f := 𝟙 U) (g := g₁)).symm
  · exact 𝟙 _

noncomputable def chartGlue {U W : Scheme.{u}} (g₀ g₁ : W ⟶ U)
    [IsOpenImmersion g₀] [IsOpenImmersion g₁] : Scheme.GlueData.{u} where
  J := ULift.{u} Bool
  U := fun _ => U
  V := fun i => chartIntersection U W i.1.down i.2.down
  f := fun i j => chartInclusion g₀ g₁ i.down j.down
  f_id := by rintro ⟨i⟩; cases i <;> dsimp [chartInclusion] <;> infer_instance
  t := fun i j => chartTransposition U W i.down j.down
  t_id := by rintro ⟨i⟩; cases i <;> rfl
  t' := fun i j k => chartTriple g₀ g₁ i.down j.down k.down
  t_fac := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    cases i <;> cases j <;> cases k <;>
      dsimp only [chartTriple, chartTransposition, chartInclusion] <;>
      simp only [Category.comp_id, Category.id_comp, pullback.lift_snd,
        fst_eq_snd_of_mono_eq]
  cocycle := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    cases i <;> cases j <;> cases k <;>
      dsimp only [chartTriple, chartInclusion] <;> apply pullback.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, fst_eq_snd_of_mono_eq] <;>
      first
      | simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U) (g := g₀)).symm
      | simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U) (g := g₁)).symm
      | simpa only [Category.comp_id] using (pullback.condition (f := g₀) (g := 𝟙 U))
      | simpa only [Category.comp_id] using (pullback.condition (f := g₁) (g := 𝟙 U))
      | simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U) (g := g₀))
      | simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 U) (g := g₁))
      | simpa only [Category.comp_id] using (pullback.condition (f := g₀) (g := 𝟙 U)).symm
      | simpa only [Category.comp_id] using (pullback.condition (f := g₁) (g := 𝟙 U)).symm
  f_open := fun _ _ => inferInstance

noncomputable def gluing (a b : R) : Scheme.GlueData.{u} :=
  chartGlue chartOpen (chartOpenOther a b)

theorem gluing_overlap (a b : R) :
    chartOpen ≫ (gluing a b).ι ⟨false⟩ =
      chartOpenOther a b ≫ (gluing a b).ι ⟨true⟩ := by
  simpa [gluing, chartGlue, chartInclusion, chartTransposition] using
    ((gluing a b).glue_condition ⟨false⟩ ⟨true⟩).symm

noncomputable def glueMap {Y : Scheme.{u}} (a b : R)
    (k₀ k₁ : Spec (CommRingCat.of (Thick (Polynomial R))) ⟶ Y)
    (h : chartOpen ≫ k₀ = chartOpenOther a b ≫ k₁) : (gluing a b).glued ⟶ Y :=
  Multicoequalizer.desc (gluing a b).diagram Y
    (fun i => if i.down then k₁ else k₀) (by
      rintro ⟨⟨i⟩, ⟨j⟩⟩
      cases i <;> cases j <;>
        simp only [gluing, chartGlue, chartInclusion, chartTransposition,
          CategoryTheory.GlueData.diagram, Category.id_comp, Category.assoc] <;>
        first | exact h | exact h.symm | rfl)

theorem ι_glueMap {Y : Scheme.{u}} (a b : R)
    (k₀ k₁ : Spec (CommRingCat.of (Thick (Polynomial R))) ⟶ Y)
    (h : chartOpen ≫ k₀ = chartOpenOther a b ≫ k₁) (i : ULift.{u} Bool) :
    (gluing a b).ι i ≫ glueMap a b k₀ k₁ h = if i.down then k₁ else k₀ :=
  Multicoequalizer.π_desc _ _ _ _ _

noncomputable def projection (a b : R) : (gluing a b).glued ⟶ Spec (CommRingCat.of R) :=
  glueMap a b (Spec.map (CommRingCat.ofHom chartScalar)) (Spec.map (CommRingCat.ofHom chartScalar))
    (by
      simp only [chartOpenOther, chartOpen, Category.assoc, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change overlapIn (chartScalar r) = overlapSwap a b (overlapIn (chartScalar r))
      apply TrivSqZeroExt.ext
      · simp [overlapIn, overlapSwap, thickMap, chartScalar, Polynomial.toLaurent_C]
      · simp [overlapIn, overlapSwap, thickMap, chartScalar])

theorem ι_projection (a b : R) (i : ULift.{u} Bool) :
    (gluing a b).ι i ≫ projection a b = Spec.map (CommRingCat.ofHom chartScalar) := by
  unfold projection
  rw [ι_glueMap]
  split <;> rfl

def thickLinearEquiv (A : Type u) [CommRing A] :
    Thick A ≃ₗ[A] (A × A × A × A) where
  toFun x := ⟨x.fst, x.snd⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chartScalar_flat : (chartScalar (R := R)).Flat := by
  apply RingHom.Flat.comp
  · exact (RingHom.flat_algebraMap_iff (R := R) (S := Polynomial R)).mpr inferInstance
  · change (algebraMap (Polynomial R) (Thick (Polynomial R))).Flat
    apply RingHom.flat_algebraMap_iff.mpr
    exact Module.Flat.of_linearEquiv (thickLinearEquiv _)

theorem projection_flat (a b : R) : AlgebraicGeometry.Flat (projection a b) := by
  let 𝒰 := (gluing a b).openCover
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change IsAffine (Spec (CommRingCat.of (Thick (Polynomial R))))
    infer_instance
  apply HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Flat.{u}) 𝒰
  intro i
  have e : 𝒰.f i ≫ projection a b = Spec.map (CommRingCat.ofHom chartScalar) :=
    ι_projection a b (show ULift.{u} Bool from i)
  rw [e]
  exact HasRingHomProperty.appTop (P := @AlgebraicGeometry.Flat.{u}) _
    (AlgebraicGeometry.Flat.SpecMap_iff.mpr chartScalar_flat)

theorem chartScalar_finiteType : (chartScalar (R := R)).FiniteType := by
  apply RingHom.FiniteType.comp
  · change (algebraMap (Polynomial R) (Thick (Polynomial R))).FiniteType
    apply RingHom.finiteType_algebraMap.mpr
    haveI : Module.Finite (Polynomial R) (Thick (Polynomial R)) :=
      Module.Finite.of_surjective (thickLinearEquiv (Polynomial R)).symm.toLinearMap
        (thickLinearEquiv (Polynomial R)).symm.surjective
    exact Module.Finite.finiteType _
  · exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R (Polynomial R))

theorem projection_finiteType (a b : R) : LocallyOfFiniteType (projection a b) := by
  let 𝒰 := (gluing a b).openCover
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change IsAffine (Spec (CommRingCat.of (Thick (Polynomial R))))
    infer_instance
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType.{u}) 𝒰
  intro i
  have e : 𝒰.f i ≫ projection a b = Spec.map (CommRingCat.ofHom chartScalar) :=
    ι_projection a b (show ULift.{u} Bool from i)
  rw [e]
  exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType.{u}) _
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).mpr chartScalar_finiteType)

noncomputable abbrev Sections (a b : R) := Scheme.Γ.obj (Opposite.op (gluing a b).glued)

noncomputable def restriction (a b : R) (i : ULift.{u} Bool) :
    Sections a b ⟶ CommRingCat.of (Thick (Polynomial R)) :=
  ((gluing a b).ι i).appTop ≫ (Scheme.ΓSpecIso _).hom

theorem specAppTopRecover {A B : CommRingCat.{u}} (f : A ⟶ B) :
    (Scheme.ΓSpecIso A).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso B).hom = f := by
  rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem appTop_of_spec_comp {A B : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : A ⟶ B) (g : Spec A ⟶ Y) :
    (Spec.map f ≫ g).appTop ≫ (Scheme.ΓSpecIso B).hom =
      g.appTop ≫ (Scheme.ΓSpecIso A).hom ≫ f := by
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    ← Category.assoc]

theorem restriction_compatible (a b : R) (z : Sections a b) :
    overlapIn ((restriction a b ⟨false⟩).hom z) =
      overlapSwap a b (overlapIn ((restriction a b ⟨true⟩).hom z)) := by
  let f := CommRingCat.ofHom (overlapIn (R := R))
  let e := (overlapEquiv a b).toCommRingCatIso.hom
  have hc : Spec.map f ≫ (gluing a b).ι ⟨false⟩ =
      Spec.map (f ≫ e) ≫ (gluing a b).ι ⟨true⟩ := by
    rw [Spec.map_comp]
    exact gluing_overlap a b
  have h := (appTop_of_spec_comp f ((gluing a b).ι ⟨false⟩)).symm.trans
    ((congrArg (fun (g : Spec (CommRingCat.of (Thick (LaurentPolynomial R))) ⟶ (gluing a b).glued) =>
      g.appTop ≫ (Scheme.ΓSpecIso _).hom) hc).trans
      (appTop_of_spec_comp (f ≫ e) ((gluing a b).ι ⟨true⟩)))
  exact congrArg (fun g : Sections a b ⟶ _ => g.hom z) h

noncomputable def sectionScalar (a b : R) : R →+* Sections a b :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (projection a b).appTop).hom

theorem restriction_scalar (a b : R) (i : ULift.{u} Bool) :
    (restriction a b i).hom.comp (sectionScalar a b) = chartScalar := by
  have h : (projection a b).appTop ≫ ((gluing a b).ι i).appTop =
      (Spec.map (CommRingCat.ofHom chartScalar)).appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (ι_projection a b i))
  have hcat : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (projection a b).appTop ≫ restriction a b i =
      CommRingCat.ofHom (chartScalar (R := R)) := by
    unfold restriction
    calc
      _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          ((projection a b).appTop ≫ ((gluing a b).ι i).appTop) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Thick (Polynomial R)))).hom :=
        congrArg (fun k => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ k)
          (Category.assoc _ _ _).symm
      _ = _ := by
        rw [h]
        exact specAppTopRecover _
  exact congrArg CommRingCat.Hom.hom hcat

noncomputable def polyEval {S : Type u} [CommRing S] (z : S) :
    Polynomial (ULift.{u} ℤ) →+* S :=
  Polynomial.eval₂RingHom ((Int.castRingHom S).comp ULift.ringEquiv.toRingHom) z

theorem polyEval_X {S : Type u} [CommRing S] (z : S) :
    polyEval z Polynomial.X = z := Polynomial.eval₂_X _ _

theorem polyEval_comp {S T : Type u} [CommRing S] [CommRing T] (f : S →+* T) (z : S) :
    f.comp (polyEval z) = polyEval (f z) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [polyEval]
  · simp [polyEval]

theorem restriction_joint_injective (a b : R) {v w : Sections a b}
    (h : ∀ i, (restriction a b i).hom v = (restriction a b i).hom w) : v = w := by
  let g (z : Sections a b) :=
    (gluing a b).glued.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (polyEval z))
  have hg (i : ULift.{u} Bool) : (gluing a b).ι i ≫ g v = (gluing a b).ι i ≫ g w := by
    have hh : ((gluing a b).ι i).appTop.hom v = ((gluing a b).ι i).appTop.hom w :=
      (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective (h i)
    simp only [g, ← Category.assoc, Scheme.toSpecΓ_naturality]
    rw [Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun f => (Spec (CommRingCat.of (Thick (Polynomial R)))).toSpecΓ ≫ Spec.map f)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change ((((gluing a b).ι i).appTop.hom.comp (polyEval v)) p) =
      ((((gluing a b).ι i).appTop.hom.comp (polyEval w)) p)
    exact DFunLike.congr_fun
      ((polyEval_comp _ v).trans ((congrArg polyEval hh).trans (polyEval_comp _ w).symm)) p
  have hgw : g v = g w := Multicoequalizer.hom_ext _ _ _ hg
  have hh := congrArg (fun (f : (gluing a b).glued ⟶ _) =>
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ULift.{u} ℤ)))).inv ≫ f.appTop).hom Polynomial.X) hgw
  have recover (z : Sections a b) :
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ULift.{u} ℤ)))).inv ≫
        (g z).appTop).hom Polynomial.X = z := by
    have e : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ULift.{u} ℤ)))).inv ≫
        (g z).appTop = CommRingCat.ofHom (polyEval z) := by
      dsimp only [g]
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      exact specAppTopRecover _
    exact (congrArg (fun (f : CommRingCat.of (Polynomial (ULift.{u} ℤ)) ⟶ Sections a b) =>
      f.hom Polynomial.X) e).trans (polyEval_X z)
  exact (recover v).symm.trans (hh.trans (recover w))

theorem makeSection_compatible (a b : R) (v₀ v₁ : Thick (Polynomial R))
    (h : overlapIn v₀ = overlapSwap a b (overlapIn v₁)) :
    chartOpen ≫ Spec.map (CommRingCat.ofHom (polyEval v₀)) =
      chartOpenOther a b ≫ Spec.map (CommRingCat.ofHom (polyEval v₁)) := by
  simp only [chartOpenOther, chartOpen, Category.assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change (overlapIn.comp (polyEval v₀)) p = ((overlapSwap a b).comp (overlapIn.comp (polyEval v₁))) p
  rw [polyEval_comp, polyEval_comp, polyEval_comp, h]

noncomputable def makeSection (a b : R)
    (v₀ v₁ : Thick (Polynomial R))
    (h : overlapIn v₀ = overlapSwap a b (overlapIn v₁)) : Sections a b :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ULift.{u} ℤ)))).inv ≫
    (glueMap a b (Spec.map (CommRingCat.ofHom (polyEval v₀)))
      (Spec.map (CommRingCat.ofHom (polyEval v₁))) (makeSection_compatible a b v₀ v₁ h)).appTop).hom
    Polynomial.X

theorem restriction_makeSection (a b : R)
    (v₀ v₁ : Thick (Polynomial R))
    (h : overlapIn v₀ = overlapSwap a b (overlapIn v₁)) (i : ULift.{u} Bool) :
    (restriction a b i).hom (makeSection a b v₀ v₁ h) = if i.down then v₁ else v₀ := by
  let g := glueMap a b (Spec.map (CommRingCat.ofHom (polyEval v₀)))
    (Spec.map (CommRingCat.ofHom (polyEval v₁))) (makeSection_compatible a b v₀ v₁ h)
  let A := CommRingCat.of (Polynomial (ULift.{u} ℤ))
  let B := CommRingCat.of (Thick (Polynomial R))
  let w := if i.down then v₁ else v₀
  change (((Scheme.ΓSpecIso A).inv ≫ g.appTop) ≫
    (((gluing a b).ι i).appTop ≫ (Scheme.ΓSpecIso B).hom)).hom Polynomial.X = w
  have hg : (gluing a b).ι i ≫ g = Spec.map (CommRingCat.ofHom (polyEval w)) := by
    rw [ι_glueMap]
    cases i with | up i => cases i <;> rfl
  have hcomp : g.appTop ≫ ((gluing a b).ι i).appTop =
      (Spec.map (CommRingCat.ofHom (polyEval w))).appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop hg)
  have he : (((Scheme.ΓSpecIso A).inv ≫ g.appTop) ≫
      (((gluing a b).ι i).appTop ≫ (Scheme.ΓSpecIso B).hom)) =
      CommRingCat.ofHom (polyEval w) := calc
    _ = (Scheme.ΓSpecIso A).inv ≫
        (g.appTop ≫ ((gluing a b).ι i).appTop) ≫ (Scheme.ΓSpecIso B).hom := by
      exact (Category.assoc _ _ _).trans
        (congrArg (fun h => (Scheme.ΓSpecIso A).inv ≫ h) (Category.assoc _ _ _).symm)
    _ = _ := by
      rw [hcomp]
      exact specAppTopRecover _
  rw [he]
  exact Polynomial.eval₂_X _ _

noncomputable def chartEval {B : Type u} [CommRing B]
    (f : R →+* B) (x : B) : Thick (Polynomial R) →+* B :=
  (Polynomial.eval₂RingHom f x).comp (TrivSqZeroExt.fstHom (Polynomial R) _ _).toRingHom

theorem chartEval_var {B : Type u} [CommRing B] (f : R →+* B) (x : B) :
    chartEval f x chartVar = x := Polynomial.eval₂_X _ _

theorem chartEval_scalar {B : Type u} [CommRing B] (f : R →+* B) (x : B) :
    (chartEval f x).comp chartScalar = f :=
  RingHom.ext fun r => Polynomial.eval₂_C _ _

theorem chartHom_ext {B : Type u} [CommRing B] [IsDomain B]
    {f g : Thick (Polynomial R) →+* B}
    (h₁ : f.comp chartScalar = g.comp chartScalar)
    (h₂ : f chartVar = g chartVar) : f = g := by
  have hn (k : Thick (Polynomial R) →+* B)
      (z : Polynomial R × Polynomial R × Polynomial R) : k (TrivSqZeroExt.inr z) = 0 := by
    have hh : k (TrivSqZeroExt.inr z) * k (TrivSqZeroExt.inr z) = 0 := by
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    exact (mul_self_eq_zero.mp hh)
  have he : f.comp (TrivSqZeroExt.inlHom _ _) = g.comp (TrivSqZeroExt.inlHom _ _) :=
    Polynomial.ringHom_ext (fun r => RingHom.congr_fun h₁ r) h₂
  ext x
  have hx : TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd = x := by
    apply TrivSqZeroExt.ext <;> simp
  rw [← hx, map_add, map_add, hn f, hn g, add_zero, add_zero]
  exact RingHom.congr_fun he x.fst

theorem overlap_swap_chartVar (a b : R) :
    overlapSwap a b (overlapIn chartVar) * overlapIn chartVar = 1 := by
  apply TrivSqZeroExt.ext
  · change invert (Polynomial.toLaurent (Polynomial.X : Polynomial R)) *
      Polynomial.toLaurent Polynomial.X = 1
    rw [Polynomial.toLaurent_X, invert_T, ← T_add]
    norm_num
  · simp [overlapSwap, overlapIn, thickMap, chartVar, TrivSqZeroExt.snd_mul]

theorem overlapVar_lift {B : Type u} [CommRing B]
    (f : Thick (Polynomial R) →+* B) (h : IsUnit (f chartVar)) :
    ∃ k : Thick (LaurentPolynomial R) →+* B, k.comp overlapIn = f := by
  letI := overlap_localization (R := R)
  exact ⟨IsLocalization.Away.lift (S := Thick (LaurentPolynomial R)) chartVar h,
    RingHom.ext fun x => IsLocalization.Away.lift_eq _ h x⟩

noncomputable abbrev ChartSpec (R : Type u) [CommRing R] := Spec (CommRingCat.of (Thick (Polynomial R)))
noncomputable abbrev OverlapSpec (R : Type u) [CommRing R] := Spec (CommRingCat.of (Thick (LaurentPolynomial R)))

noncomputable def chartIn (a b : R) (i : Bool) : ChartSpec R ⟶ (gluing a b).glued :=
  (gluing a b).ι ⟨i⟩

instance (a b : R) (i : Bool) : IsOpenImmersion (chartIn a b i) :=
  (gluing a b).ι_isOpenImmersion ⟨i⟩

noncomputable def overlapLeg (a b : R) (i : Bool) : OverlapSpec R ⟶ ChartSpec R :=
  if i then chartOpenOther a b else chartOpen

theorem chart_swap_overlap (a b : R) (i : Bool) :
    overlapLeg a b i ≫ chartIn a b i = overlapLeg a b (!i) ≫ chartIn a b (!i) := by
  cases i
  · exact gluing_overlap a b
  · exact (gluing_overlap a b).symm

theorem spec_comp_injective {A V K : Type u} [CommRing A] [CommRing V] [CommRing K]
    (v : V →+* K) (hv : Function.Injective v)
    {p q : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A)}
    (h : Spec.map (CommRingCat.ofHom v) ≫ p = Spec.map (CommRingCat.ofHom v) ≫ q) : p = q := by
  obtain ⟨p, rfl⟩ := Spec.map_surjective p
  obtain ⟨q, rfl⟩ := Spec.map_surjective q
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have he := Spec.map_injective h
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact hv (congrArg (fun r => r.hom x) he)

theorem overlap_leg_eq {B : Type u} [CommRing B]
    (a b : R) (i : Bool) (k : Thick (LaurentPolynomial R) →+* B) :
    Spec.map (CommRingCat.ofHom k) ≫ overlapLeg a b i =
      Spec.map (CommRingCat.ofHom
        (if i then (k.comp (overlapSwap a b)).comp overlapIn else k.comp overlapIn)) := by
  cases i <;>
    simp [overlapLeg, chartOpenOther, chartOpen, ← Spec.map_comp, ← Category.assoc] <;> rfl

theorem overlap_lift {B : Type u} [CommRing B] (a b : R) (i : Bool)
    (f : Thick (Polynomial R) →+* B) (h : IsUnit (f chartVar)) :
    ∃ k : Spec (CommRingCat.of B) ⟶ OverlapSpec R,
      k ≫ overlapLeg a b i = Spec.map (CommRingCat.ofHom f) := by
  obtain ⟨k, hk⟩ := overlapVar_lift f h
  cases i
  · exact ⟨Spec.map (CommRingCat.ofHom k), by rw [overlap_leg_eq]; simpa using congrArg (fun r => Spec.map (CommRingCat.ofHom r)) hk⟩
  · refine ⟨Spec.map (CommRingCat.ofHom (k.comp (overlapSwap a b))), ?_⟩
    rw [overlap_leg_eq]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (congrArg k (overlapSwap_involutive a b (overlapIn x))).trans (RingHom.congr_fun hk x)

theorem overlap_coordinates {B : Type u} [CommRing B] (a b : R) (i : Bool)
    (p q : Thick (Polynomial R) →+* B) (k : Spec (CommRingCat.of B) ⟶ OverlapSpec R)
    (hp : k ≫ overlapLeg a b i = Spec.map (CommRingCat.ofHom p))
    (hq : k ≫ overlapLeg a b (!i) = Spec.map (CommRingCat.ofHom q)) :
    p chartVar * q chartVar = 1 := by
  obtain ⟨k, rfl⟩ := Spec.map_surjective k
  change Spec.map (CommRingCat.ofHom k.hom) ≫ _ = _ at hp hq
  rw [overlap_leg_eq] at hp hq
  have hh₁ := congrArg (fun g => g.hom (chartVar (R := R))) (Spec.map_injective hp)
  have hh₂ := congrArg (fun g => g.hom (chartVar (R := R))) (Spec.map_injective hq)
  have he : k.hom ((overlapSwap a b) (overlapIn chartVar)) * k.hom (overlapIn chartVar) = 1 := by
    rw [← map_mul, overlap_swap_chartVar, map_one]
  cases i
  · have h₁ : k.hom (overlapIn chartVar) = p chartVar := hh₁
    have h₂ : k.hom ((overlapSwap a b) (overlapIn chartVar)) = q chartVar := hh₂
    exact (congrArg₂ (· * ·) h₁ h₂).symm.trans ((mul_comm _ _).trans he)
  · have h₁ : k.hom ((overlapSwap a b) (overlapIn chartVar)) = p chartVar := hh₁
    have h₂ : k.hom (overlapIn chartVar) = q chartVar := hh₂
    exact (congrArg₂ (· * ·) h₁ h₂).symm.trans he

theorem glue_has_overlap (D : Scheme.GlueData.{u}) (i j : D.J)
    {Y : Scheme.{u}} (p : Y ⟶ D.U i) (q : Y ⟶ D.U j)
    (h : p ≫ D.ι i = q ≫ D.ι j) :
    ∃ r : Y ⟶ D.V (i, j), r ≫ D.f i j = p ∧ r ≫ D.t i j ≫ D.f j i = q := by
  let c := PullbackCone.mk p q h
  let l := D.vPullbackConeIsLimit i j
  exact ⟨l.lift c, l.fac c WalkingCospan.left, l.fac c WalkingCospan.right⟩

theorem overlap_factor {Y : Scheme.{u}} (a b : R) (i : Bool)
    (p q : Y ⟶ ChartSpec R)
    (h : p ≫ chartIn a b i = q ≫ chartIn a b (!i)) :
    ∃ r : Y ⟶ OverlapSpec R, r ≫ overlapLeg a b i = p ∧ r ≫ overlapLeg a b (!i) = q := by
  cases i
  · have ⟨r, hr, hs⟩ := glue_has_overlap (gluing a b) ⟨false⟩ ⟨true⟩ p q h
    refine ⟨r, hr, ?_⟩
    let r' : Y ⟶ OverlapSpec R := r
    have e : r' ≫ 𝟙 (OverlapSpec R) ≫ chartOpenOther a b =
        r' ≫ chartOpenOther a b :=
      congrArg (fun (t : OverlapSpec R ⟶ ChartSpec R) => r' ≫ t) (Category.id_comp _)
    exact e.symm.trans hs
  · have ⟨r, hr, hs⟩ := glue_has_overlap (gluing a b) ⟨true⟩ ⟨false⟩ p q h
    refine ⟨r, hr, ?_⟩
    let r' : Y ⟶ OverlapSpec R := r
    have e : r' ≫ 𝟙 (OverlapSpec R) ≫ chartOpen =
        r' ≫ chartOpen :=
      congrArg (fun (t : OverlapSpec R ⟶ ChartSpec R) => r' ≫ t) (Category.id_comp _)
    exact e.symm.trans hs

theorem chart_factor {V : Type u} [CommRing V] [IsLocalRing V] (a b : R)
    (p : Spec (CommRingCat.of V) ⟶ (gluing a b).glued) :
    ∃ (i : Bool) (q : Spec (CommRingCat.of V) ⟶ ChartSpec R), q ≫ chartIn a b i = p := by
  obtain ⟨⟨i⟩, y, hy⟩ := (gluing a b).ι_jointly_surjective (p (IsLocalRing.closedPoint V))
  have hr : Set.range p ⊆ Set.range (chartIn a b i) := by
    rintro _ ⟨x, rfl⟩
    apply (IsLocalRing.specializes_closedPoint x).mem_open
    · exact (chartIn a b i).isOpenEmbedding.isOpen_range.preimage p.continuous
    · exact ⟨y, hy⟩
  exact ⟨i, IsOpenImmersion.lift (chartIn a b i) p hr, IsOpenImmersion.lift_fac _ _ _⟩

theorem fraction_dichotomy {V K : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] (x : K) :
    (∃ z, algebraMap V K z = x) ∨ (∃ z, algebraMap V K z = x⁻¹) := by
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors V) x
  change x * algebraMap V K q = algebraMap V K p at h
  have hq : algebraMap V K q ≠ 0 := (IsLocalization.map_units K q).ne_zero
  obtain ⟨z, hz | hz⟩ := PreValuationRing.cond' (q : V) p
  · left
    refine ⟨z, mul_right_cancel₀ hq ?_⟩
    rw [h, ← map_mul, mul_comm z, hz]
  · right
    have hh : algebraMap V K p * algebraMap V K z = algebraMap V K q := by rw [← map_mul, hz]
    have hm : x * algebraMap V K z = 1 := by
      apply mul_right_cancel₀ hq
      linear_combination algebraMap V K z * h + hh
    exact ⟨z, eq_inv_of_mul_eq_one_right hm⟩

theorem chart_val_extension (a b : R) (S : ValuativeCommSq (projection a b))
    (i : Bool) (p : Thick (Polynomial R) →+* S.K) (z : S.R)
    (hp : Spec.map (CommRingCat.ofHom p) ≫ chartIn a b i = S.i₁)
    (hz : algebraMap S.R S.K z = p chartVar) :
    S.commSq.HasLift := by
  obtain ⟨h, hh⟩ := Spec.map_surjective S.i₂
  have hproj : chartIn a b i ≫ projection a b = Spec.map (CommRingCat.ofHom chartScalar) :=
    ι_projection a b ⟨i⟩
  have hbase : p.comp chartScalar = (algebraMap S.R S.K).comp h.hom := by
    have hc := S.commSq.w
    rw [← hp, ← hh, Category.assoc, hproj, ← Spec.map_comp, ← Spec.map_comp] at hc
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hc)
  let q := chartEval h.hom z
  have hq : (algebraMap S.R S.K).comp q = p := by
    apply chartHom_ext
    · rw [RingHom.comp_assoc, chartEval_scalar, hbase]
    · exact (congrArg (algebraMap S.R S.K) (chartEval_var h.hom z)).trans hz
  refine ⟨⟨Spec.map (CommRingCat.ofHom q) ≫ chartIn a b i, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    exact (congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ chartIn a b i) hq).trans hp
  · rw [Category.assoc, hproj, ← Spec.map_comp]
    exact (congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (chartEval_scalar h.hom z)).trans hh

theorem projection_valuative_existence (a b : R) : ValuativeCriterion.Existence (projection a b) := by
  intro S
  obtain ⟨i, p, hp⟩ := chart_factor a b S.i₁
  obtain ⟨p, rfl⟩ := Spec.map_surjective p
  rcases fraction_dichotomy (V := S.R) (p.hom (chartVar (R := R))) with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact chart_val_extension a b S i p.hom z hp hz
  · by_cases hv : p.hom (chartVar (R := R)) = 0
    · exact chart_val_extension a b S i p.hom 0 hp (by rw [map_zero, hv])
    obtain ⟨k, hk⟩ := overlap_lift a b i p.hom (isUnit_iff_ne_zero.mpr hv)
    obtain ⟨q, hq⟩ := Spec.map_surjective (k ≫ overlapLeg a b (!i))
    change Spec.map (CommRingCat.ofHom q.hom) = _ at hq
    apply chart_val_extension a b S (!i) q.hom z
    · rw [hq, Category.assoc, ← chart_swap_overlap a b i, ← Category.assoc, hk]
      exact hp
    · rw [hz]
      exact (eq_inv_of_mul_eq_one_right
        (overlap_coordinates a b i p.hom q.hom k hk hq.symm)).symm

theorem chart_range_inter (a b : R) (i : Bool) :
    Set.range (chartIn a b i) ∩ Set.range (chartIn a b (!i)) =
      Set.range (overlapLeg a b i ≫ chartIn a b i) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have h := hx.trans hy.symm
    cases i
    · obtain ⟨w, hw, _⟩ := ((gluing a b).ι_eq_iff ⟨false⟩ ⟨true⟩ x y).mp h
      have hw' : chartOpen w = x := hw
      exact ⟨w, (congrArg (chartIn a b false) hw').trans hx⟩
    · obtain ⟨w, hw, _⟩ := ((gluing a b).ι_eq_iff ⟨true⟩ ⟨false⟩ x y).mp h
      have hw' : chartOpenOther a b w = x := hw
      exact ⟨w, (congrArg (chartIn a b true) hw').trans hx⟩
  · rintro ⟨w, rfl⟩
    refine ⟨⟨overlapLeg a b i w, rfl⟩, ⟨overlapLeg a b (!i) w, ?_⟩⟩
    exact (congrArg (fun (f : OverlapSpec R ⟶ (gluing a b).glued) => f w)
      (chart_swap_overlap a b i)).symm

theorem gluing_compact (a b : R) : CompactSpace (gluing a b).glued := by
  constructor
  have h : Set.univ = Set.range (chartIn a b false) ∪ Set.range (chartIn a b true) := by
    ext x
    simp only [Set.mem_univ, true_iff, Set.mem_union]
    obtain ⟨⟨i⟩, y, hy⟩ := (gluing a b).ι_jointly_surjective x
    cases i
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  rw [h]
  exact (isCompact_range (chartIn a b false).continuous).union
    (isCompact_range (chartIn a b true).continuous)

theorem gluing_qsep (a b : R) : QuasiSeparatedSpace (gluing a b).glued := by
  apply Scheme.quasiSeparatedSpace_of_isOpenCover (X := (gluing a b).glued)
    (fun (i : ULift.{u} Bool) => (chartIn a b i.down).opensRange)
  · exact (gluing a b).openCover.isOpenCover_opensRange
  · intro i
    exact isAffineOpen_opensRange (chartIn a b i.down)
  · rintro ⟨i⟩ ⟨j⟩
    change IsCompact (Set.range (chartIn a b i) ∩ Set.range (chartIn a b j))
    cases i <;> cases j
    · simpa only [Set.inter_self] using isCompact_range (chartIn a b false).continuous
    · change IsCompact (Set.range (chartIn a b false) ∩ Set.range (chartIn a b (!false)))
      rw [chart_range_inter a b false]
      exact isCompact_range (overlapLeg a b false ≫ chartIn a b false).continuous
    · change IsCompact (Set.range (chartIn a b true) ∩ Set.range (chartIn a b (!true)))
      rw [chart_range_inter a b true]
      exact isCompact_range (overlapLeg a b true ≫ chartIn a b true).continuous
    · simpa only [Set.inter_self] using isCompact_range (chartIn a b true).continuous

theorem chart_valuative_uniqueness {V K : Type u} [CommRing V] [CommRing K]
    (v : V →+* K) (hv : Function.Injective v) (a b : R) (i j : Bool)
    (p q : Spec (CommRingCat.of V) ⟶ ChartSpec R)
    (h : Spec.map (CommRingCat.ofHom v) ≫ p ≫ chartIn a b i =
      Spec.map (CommRingCat.ofHom v) ≫ q ≫ chartIn a b j) :
    p ≫ chartIn a b i = q ≫ chartIn a b j := by
  by_cases hij : i = j
  · subst j
    congr 1
    apply spec_comp_injective v hv
    simpa only [← Category.assoc, cancel_mono] using h
  have hj : j = !i := by cases i <;> cases j <;> first | rfl | contradiction
  subst j
  obtain ⟨p, rfl⟩ := Spec.map_surjective p
  obtain ⟨q, rfl⟩ := Spec.map_surjective q
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  obtain ⟨k, h₁, h₂⟩ := overlap_factor a b i
    (Spec.map (CommRingCat.ofHom (v.comp p.hom)))
    (Spec.map (CommRingCat.ofHom (v.comp q.hom))) h
  have hu : p.hom (chartVar (R := R)) * q.hom chartVar = 1 := by
    apply hv
    rw [map_mul, map_one]
    exact overlap_coordinates a b i _ _ k h₁ h₂
  obtain ⟨r, hr⟩ := overlap_lift a b i p.hom (isUnit_iff_exists_inv.mpr ⟨_, hu⟩)
  have he : Spec.map (CommRingCat.ofHom p.hom) ≫ chartIn a b i =
      (r ≫ overlapLeg a b (!i)) ≫ chartIn a b (!i) := by
    rw [Category.assoc, ← chart_swap_overlap a b i, ← Category.assoc, hr]
  change Spec.map (CommRingCat.ofHom p.hom) ≫ chartIn a b i =
    Spec.map (CommRingCat.ofHom q.hom) ≫ chartIn a b (!i)
  rw [he]
  apply congrArg (fun x => x ≫ chartIn a b (!i))
  apply spec_comp_injective v hv
  apply (cancel_mono (chartIn a b (!i))).mp
  simp only [Category.assoc]
  rw [← Category.assoc r, ← he]
  simpa only [Category.assoc, Spec.map_comp, CommRingCat.ofHom_hom] using h

theorem projection_valuative_uniqueness (a b : R) : ValuativeCriterion.Uniqueness (projection a b) := by
  intro S
  constructor
  intro p q
  apply CommSq.LiftStruct.ext
  obtain ⟨i, x, hx⟩ := chart_factor a b p.l
  obtain ⟨j, y, hy⟩ := chart_factor a b q.l
  rw [← hx, ← hy]
  apply chart_valuative_uniqueness (algebraMap S.R S.K) (IsFractionRing.injective _ _)
  rw [hx, hy, p.fac_left, q.fac_left]

theorem projection_proper (a b : R) : IsProper (projection a b) := by
  letI : CompactSpace (gluing a b).glued := gluing_compact a b
  letI : QuasiSeparatedSpace (gluing a b).glued := gluing_qsep a b
  letI : QuasiSeparated (projection a b) := QuasiSeparated.of_quasiSeparatedSpace _
  letI : QuasiCompact (projection a b) :=
    quasiCompact_of_compactSpace (projection a b)
  letI : LocallyOfFiniteType (projection a b) := projection_finiteType a b
  apply IsProper.of_valuativeCriterion
  exact ValuativeCriterion.iff.mpr ⟨projection_valuative_existence a b,
    projection_valuative_uniqueness a b⟩

@[simp] theorem overlapIn_fst (z : Thick (Polynomial R)) :
    (overlapIn z).fst = Polynomial.toLaurent z.fst := rfl

@[simp] theorem overlapIn_snd (z : Thick (Polynomial R)) :
    (overlapIn z).snd =
      (Polynomial.toLaurent z.snd.1, Polynomial.toLaurent z.snd.2.1,
        Polynomial.toLaurent z.snd.2.2) := by
  simp [overlapIn, thickMap]

@[simp] theorem overlapSwap_fst (a b : R) (z : Thick (LaurentPolynomial R)) :
    (overlapSwap a b z).fst = invert z.fst := rfl

@[simp] theorem overlapSwap_snd (a b : R) (z : Thick (LaurentPolynomial R)) :
    (overlapSwap a b z).snd =
      (-(T (-2)) * invert z.snd.1 + (T (-1) * LaurentPolynomial.C a) * invert z.snd.2.1 +
        (T (-1) * LaurentPolynomial.C b) * invert z.snd.2.2,
        invert z.snd.2.1, invert z.snd.2.2) := rfl

theorem laurent_shift_coeff (r : R) (k n : ℤ) (p : LaurentPolynomial R) :
    (LaurentPolynomial.C r * T k * p).coeff n = r * p.coeff (n - k) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp only [sub_eq_add_neg, add_comm n]

theorem toLaurent_coeff_neg (p : Polynomial R) {n : ℤ} (hn : n < 0) :
    (Polynomial.toLaurent p).coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨m, hm⟩
  change (m : ℤ) = n at hm
  omega

theorem toLaurent_coeff_zero (p : Polynomial R) :
    (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (Finsupp.mapDomain Nat.castEmbedding p.toFinsupp.coeff) (Nat.castEmbedding 0) =
    p.toFinsupp.coeff 0
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective p.toFinsupp.coeff 0

theorem restriction_syzygy (a b : R) (v : Sections a b) :
    a * (((restriction a b ⟨true⟩).hom v).snd.2.1.coeff 0) +
      b * (((restriction a b ⟨true⟩).hom v).snd.2.2.coeff 0) = 0 := by
  let v₀ := (restriction a b ⟨false⟩).hom v
  let v₁ := (restriction a b ⟨true⟩).hom v
  have ha := congrArg (fun x : Thick (LaurentPolynomial R) => x.snd.1.coeff (-1))
    (restriction_compatible a b v)
  dsimp only at ha
  simp only [overlapIn_snd, overlapSwap_snd, Prod.fst, Prod.snd] at ha
  rw [mul_comm (T (-1)) (LaurentPolynomial.C a), mul_comm (T (-1)) (LaurentPolynomial.C b),
    neg_mul, ← one_mul (T (-2) : LaurentPolynomial R), ← map_one LaurentPolynomial.C] at ha
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
    Finsupp.neg_apply, laurent_shift_coeff, invert_apply, one_mul] at ha
  change (Polynomial.toLaurent v₀.snd.1).coeff (-1) =
    -(Polynomial.toLaurent v₁.snd.1).coeff (-1) +
      a * (Polynomial.toLaurent v₁.snd.2.1).coeff 0 +
      b * (Polynomial.toLaurent v₁.snd.2.2).coeff 0 at ha
  rw [toLaurent_coeff_neg _ (by norm_num), toLaurent_coeff_neg _ (by norm_num),
    toLaurent_coeff_zero, toLaurent_coeff_zero, neg_zero, zero_add] at ha
  exact ha.symm

noncomputable def nilChart (x y : R) : Thick (Polynomial R) :=
  TrivSqZeroExt.inr (0, Polynomial.C x, Polynomial.C y)

theorem nilChart_compatible {a b x y : R} (h : a * x + b * y = 0) :
    overlapIn (nilChart x y) = overlapSwap a b (overlapIn (nilChart x y)) := by
  apply TrivSqZeroExt.ext
  · simp [overlapIn, overlapSwap, thickMap, nilChart]
  · have hh := congrArg (LaurentPolynomial.C : R →+* LaurentPolynomial R) h
    simp only [map_add, map_mul, map_zero] at hh
    simp only [overlapIn_snd, overlapSwap_snd, nilChart, TrivSqZeroExt.snd_inr, map_zero,
      mul_zero, zero_add, add_zero, Polynomial.toLaurent_C, invert_C]
    congr 1
    rw [mul_assoc, mul_assoc, ← mul_add, hh, mul_zero]

noncomputable def nilSection {a b x y : R} (h : a * x + b * y = 0) : Sections a b :=
  makeSection a b (nilChart x y) (nilChart x y) (nilChart_compatible h)

theorem restrict_nil {a b x y : R} (h : a * x + b * y = 0) (i : ULift.{u} Bool) :
    (restriction a b i).hom (nilSection h) = nilChart x y := by
  unfold nilSection
  rw [restriction_makeSection]
  split <;> rfl

noncomputable instance sectionsAlgebra (a b : R) : Algebra R (Sections a b) :=
  (sectionScalar a b).toAlgebra

theorem restriction_smul (a b : R) (i : ULift.{u} Bool) (x : R) (v : Sections a b) :
    (restriction a b i).hom (x • v) = chartScalar x * (restriction a b i).hom v := by
  rw [Algebra.smul_def, map_mul]
  exact congrArg (fun z => z * (restriction a b i).hom v) (RingHom.congr_fun (restriction_scalar a b i) x)

noncomputable def syzygyCoordinate (a b : R) : Sections a b →ₗ[R] R where
  toFun v := ((restriction a b ⟨true⟩).hom v).snd.2.2.coeff 0
  map_add' v w := by
    change ((restriction a b ⟨true⟩).hom (v + w)).snd.2.2.coeff 0 = _
    rw [map_add, TrivSqZeroExt.snd_add]
    exact Polynomial.coeff_add _ _ _
  map_smul' r v := by
    change ((restriction a b ⟨true⟩).hom (r • v)).snd.2.2.coeff 0 =
      r * ((restriction a b ⟨true⟩).hom v).snd.2.2.coeff 0
    rw [restriction_smul]
    let y := (restriction a b ⟨true⟩).hom v
    change ((TrivSqZeroExt.inl (Polynomial.C r) * y).snd.2.2).coeff 0 = r * y.snd.2.2.coeff 0
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul]

theorem nilChart_add (x y z w : R) :
    nilChart x y + nilChart z w = nilChart (x + z) (y + w) := by
  apply TrivSqZeroExt.ext
  · simp [nilChart, TrivSqZeroExt.fst_add]
  · simp [nilChart, TrivSqZeroExt.snd_add]

theorem nilChart_smul (r x y : R) :
    chartScalar r * nilChart x y = nilChart (r * x) (r * y) := by
  apply TrivSqZeroExt.ext
  · simp [chartScalar, nilChart, TrivSqZeroExt.fst_mul]
  · simp [chartScalar, nilChart, TrivSqZeroExt.snd_mul, smul_eq_mul]

theorem square_cube_power : (square : cusp.{u}) ^ 3 = cube ^ 2 := by
  apply Subtype.ext
  change (((X : Polynomial (ULift ℤ)) ^ 2) ^ 3) = (X ^ 3) ^ 2
  rw [← pow_mul, ← pow_mul]

theorem projection_not_flat_sections :
    ¬ (sectionScalar (square : cusp.{u}) cube).Flat := by
  let xR : cusp.{u} := -square ^ 2
  let yR : cusp.{u} := cube
  have hx : square * xR + cube * yR = 0 := by
    dsimp [xR, yR]
    rw [mul_neg, ← pow_succ', ← pow_two, square_cube_power, neg_add_cancel]
  have hy : (square : cusp.{u}) * cube + cube * (-square) = 0 := by ring
  let x := nilSection hx
  let y := nilSection hy
  change ¬ (algebraMap ↥cusp.{u} (Sections square cube)).Flat
  rw [RingHom.flat_algebraMap_iff]
  refine not_flat_of_cusp_relation (syzygyCoordinate square cube) ?_ x y ?_ ?_
  · intro v
    exact (cusp_syzygy _ _ (restriction_syzygy square cube v)).2
  · change ((restriction square cube ⟨true⟩).hom (nilSection hy)).snd.2.2.coeff 0 = _
    rw [restrict_nil]
    exact Polynomial.coeff_C_zero
  · refine restriction_joint_injective square cube ?_
    intro i
    let r := (restriction square cube i).hom
    have hrx : r x = nilChart xR yR := restrict_nil hx i
    have hry : r y = nilChart cube (-square) := restrict_nil hy i
    change r (square • x + cube • y) = r 0
    calc
      r (square • x + cube • y) = r (square • x) + r (cube • y) := r.map_add _ _
      _ = chartScalar square * r x + chartScalar cube * r y :=
        congrArg₂ (· + ·) (restriction_smul square cube i square x) (restriction_smul square cube i cube y)
      _ = chartScalar square * nilChart xR yR + chartScalar cube * nilChart cube (-square) :=
        congrArg₂ (fun u v => chartScalar square * u + chartScalar cube * v) hrx hry
      _ = nilChart (square * xR + cube * cube) (square * yR + cube * (-square)) := by
        rw [nilChart_smul, nilChart_smul, nilChart_add]
      _ = nilChart (0 : cusp) 0 :=
        congrArg₂ nilChart (show square * xR + cube * cube = 0 from hx)
          (show square * yR + cube * (-square) = 0 from hy)
      _ = 0 := by apply TrivSqZeroExt.ext <;> simp [nilChart]
      _ = r 0 := r.map_zero.symm

end OMA.Mo325296

open OMA.Mo325296 in
theorem OMA.solution : @OMA.S_mo_325296.claim := by
  refine ⟨CommRingCat.of (↥cusp), (by change IsDomain ↥cusp; infer_instance), (gluing square cube).glued,
    projection square cube, projection_flat square cube, projection_proper square cube, projection_not_flat_sections⟩
