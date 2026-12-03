module

public import Mathlib

/-!
# A disconnected closed fiber despite an irreducible generic fiber

A flat proper morphism satisfying the stated finite-type and Noetherian assumptions over a field can have an irreducible one-dimensional generic fiber and a disconnected closed fiber.

Mathematical source: https://mathoverflow.net/questions/201016
-/

@[expose] public section

namespace OMA.S_mo_201016

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (f : X ⟶ Y)
      (sY : Y ⟶ Spec (CommRingCat.of k)),
      (Flat f →
        IsProper f →
        IsNoetherian X →
        IsNoetherian Y →
        LocallyOfFiniteType (f ≫ sY) →
        QuasiCompact (f ≫ sY) →
        LocallyOfFiniteType sY →
        QuasiCompact sY →
        ∀ [IsIntegral Y],
          (IrreducibleSpace ↥(f.fiber (genericPoint ↥Y)) →
            topologicalKrullDim ↥(f.fiber (genericPoint ↥Y)) = 1 →
            ∀ y : Y, (IsClosed ({y} : Set Y) → ConnectedSpace ↥(f.fiber y))))

end OMA.S_mo_201016

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
namespace MO201016
universe u
abbrev K := ULift.{u} ℚ
abbrev R := Polynomial K.{u}
def sq : R →+* R := (Polynomial.expand K 2).toRingHom
lemma sq_inj : Function.Injective sq := by
  exact Polynomial.expand_injective (by decide)
lemma sq_X : sq Polynomial.X = Polynomial.X ^ 2 := by simp [sq]
lemma sq_C (c : K) : sq (Polynomial.C c) = Polynomial.C c := by simp [sq]
lemma sq_integral : @Algebra.IsIntegral R R _ _ sq.toAlgebra := by
  letI : Algebra R R := sq.toAlgebra
  have hc (c : K) : algebraMap R R (Polynomial.C c) = Polynomial.C c := sq_C c
  have hx : algebraMap R R Polynomial.X = Polynomial.X ^ 2 := sq_X
  have hi : IsIntegral R (Polynomial.X : R) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by decide)
    · simp [hx]
  constructor
  intro a
  induction a using Polynomial.induction_on' with
  | add a b ha hb => exact ha.add hb
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← hc c]
    exact isIntegral_algebraMap.mul (hi.pow n)

set_option maxHeartbeats 150000 in
lemma sq_finite : sq.Finite := by
  let α : Algebra R R := sq.toAlgebra
  letI : Algebra R R := α
  have hc (c : K) : algebraMap R R (Polynomial.C c) = Polynomial.C c := sq_C c
  have hx : algebraMap R R Polynomial.X = Polynomial.X ^ 2 := sq_X
  have hgen : Algebra.FiniteType R R := by
    classical
    constructor
    refine ⟨{Polynomial.X}, ?_⟩
    apply top_unique
    intro a _
    clear ‹a ∈ (⊤ : Subalgebra R R)›
    induction a using Polynomial.induction_on' with
    | add a b ha hb => exact (Algebra.adjoin _ _).add_mem ha hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← hc c]
      exact (Algebra.adjoin _ _).mul_mem
        ((Algebra.adjoin _ _).algebraMap_mem (Polynomial.C c))
        ((Algebra.adjoin _ _).pow_mem (Algebra.subset_adjoin (by simp)) n)
  have hInt : Algebra.IsIntegral R R := sq_integral
  change @Module.Finite R R _ _ α.toModule
  exact Algebra.IsIntegral.finite
def g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom sq)
instance : IsFinite g := (IsFinite.SpecMap_iff _).2 sq_finite

instance submoduleAddSubgroup {S : Type u} [CommRing S] :
    AddSubgroupClass (Submodule S (MvPolynomial (Fin 2) S)) (MvPolynomial (Fin 2) S) where
  neg_mem := Submodule.neg_mem _

abbrev A := MvPolynomial (Fin 2) R.{u}
abbrev gr := MvPolynomial.homogeneousSubmodule (Fin 2) R.{u}
instance {S : Type u} [CommRing S] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) S) :=
  MvPolynomial.gradedAlgebra
abbrev Pj := Proj gr.{u}
abbrev P := ProjectiveSpectrum gr.{u}
abbrev Y := Spec (CommRingCat.of R.{u})
abbrev baseGeneric : PrimeSpectrum R.{u} := ⊥

def c0 : R →+* ↥(gr 0) where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)

lemma c0_surj : Function.Surjective c0 := by
  intro a
  refine ⟨MvPolynomial.constantCoeff a.1, Subtype.ext ?_⟩
  change MvPolynomial.C (a.1.coeff 0) = a.1
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · have hc : a.1.coeff d = 0 := by
      by_contra hn
      have hh : MvPolynomial.IsHomogeneous a.1 0 := a.2
      have hdeg := hh hn
      apply hd
      apply (Finsupp.degree_eq_zero_iff d).1
      rwa [Finsupp.degree_eq_weight_one]
    simp [MvPolynomial.coeff_C, hc, Ne.symm hd]

def p : Pj ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom c0)

def f : Pj ⟶ Spec (CommRingCat.of R) := p ≫ g

def s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

instance : Algebra.FiniteType ↥(gr 0) A := by
  classical
  constructor
  refine ⟨Finset.univ.image MvPolynomial.X, ?_⟩
  apply top_unique
  intro a _
  clear ‹a ∈ (⊤ : Subalgebra ↥(gr 0) A)›
  induction a using MvPolynomial.induction_on with
  | C c => exact (Algebra.adjoin _ _).algebraMap_mem (c0 c)
  | add a b ha hb => exact (Algebra.adjoin _ _).add_mem ha hb
  | mul_X a i ha =>
    exact (Algebra.adjoin _ _).mul_mem ha
      (Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

instance : IsProper p := by
  have : IsIso (CommRingCat.ofHom c0) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b h =>
      MvPolynomial.C_injective (Fin 2) R (congrArg (fun z : ↥(gr 0) => z.val) h), c0_surj⟩
  dsimp [p]
  infer_instance

instance : IsProper f := by
  dsimp [f]
  infer_instance

lemma proj_zero_component (a : A.{u}) :
    (GradedRing.proj gr 0) a = MvPolynomial.C (MvPolynomial.constantCoeff a) := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff a]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff a]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d = 0
  · subst d
    rw [← MvPolynomial.C_apply, GradedRing.proj_apply]
    have hm : MvPolynomial.C (a.coeff 0) ∈ gr 0 :=
      MvPolynomial.isHomogeneous_C _ _
    rw [DirectSum.decompose_of_mem gr.{u} hm, DirectSum.of_eq_same]
    simp
  · have hm : MvPolynomial.monomial d (a.coeff d) ∈ gr (Finsupp.degree d) :=
      MvPolynomial.isHomogeneous_monomial _ rfl
    have hn := mt (Finsupp.degree_eq_zero_iff d).1 h
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem gr.{u} hm,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
    simp [MvPolynomial.constantCoeff_monomial, h]

lemma X_irrelevant (i : Fin 2) : MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant gr :=
  HomogeneousIdeal.mem_irrelevant_of_mem gr (by decide : 0 < (1 : ℕ))
    (MvPolynomial.isHomogeneous_X R i)

lemma irrelevant_le_span :
    (HomogeneousIdeal.irrelevant gr).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → A)) := by
  intro a ha
  have hz := (HomogeneousIdeal.mem_irrelevant_iff gr a).1 ha
  rw [proj_zero_component] at hz
  have hc : a.coeff 0 = 0 :=
    (MvPolynomial.C_injective (Fin 2) R) (by simpa [MvPolynomial.constantCoeff_eq] using hz)
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  by_contra h
  apply hm0
  ext i
  by_contra hi
  exact h ⟨i, Set.mem_univ _, by simpa using hi⟩

def chartCover : Pj.{u}.AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan gr MvPolynomial.X
    (fun i => MvPolynomial.isHomogeneous_X R i) (fun _ => by decide) irrelevant_le_span

lemma flat_of_inj {S : Type u} [CommRing S] [IsDomain S]
    (φ : R.{u} →+* S) (hφ : Function.Injective φ) : φ.Flat := by
  let : Algebra R S := φ.toAlgebra
  change @Module.Flat R S _ _ Algebra.toModule
  let : Module R S := Algebra.toModule
  have : Module.IsTorsionFree R S :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hφ
  infer_instance

instance : Flat g := (Flat.SpecMap_iff).2 (flat_of_inj sq sq_inj)

set_option maxHeartbeats 250000 in
lemma proj_flat : Flat p.{u} := by
  let X (i : Fin 2) : Scheme.{u} :=
    Spec (CommRingCat.of (HomogeneousLocalization.Away gr.{u} (MvPolynomial.X i)))
  letI : ∀ i : chartCover.{u}.openCover.I₀, IsAffine (chartCover.{u}.openCover.X i) :=
    fun i => by
      change IsAffine (X i)
      dsimp only [X]
      infer_instance
  apply (HasRingHomProperty.iff_of_source_openCover
    (P := @Flat) (Q := @RingHom.Flat) (f := p) chartCover.{u}.openCover).2
  intro i
  have h : Flat (chartCover.{u}.openCover.f i ≫ p) := by
    let Xi : A.{u} := MvPolynomial.X (i : Fin 2)
    have hXi : Xi ∈ gr.{u} 1 := MvPolynomial.isHomogeneous_X R.{u} i
    let j := Proj.awayι gr.{u} Xi hXi (Nat.zero_lt_succ 0)
    change Flat (j ≫ p)
    unfold j p
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    apply (Flat.SpecMap_iff).2
    let M : Submonoid A.{u} := Submonoid.powers Xi
    let H := HomogeneousLocalization gr.{u} M
    have hM : M ≤ nonZeroDivisors A := by
      rintro a ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero i))
    haveI : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
    let ρ : H →+* Localization M :=
      { toFun := HomogeneousLocalization.val
        map_one' := by exact HomogeneousLocalization.val_one
        map_mul' := by exact HomogeneousLocalization.val_mul
        map_zero' := by exact HomogeneousLocalization.val_zero
        map_add' := by exact HomogeneousLocalization.val_add }
    have hρ : Function.Injective ρ := by
      exact HomogeneousLocalization.val_injective (𝒜 := gr.{u}) M
    have : IsDomain H := Function.Injective.isDomain ρ hρ
    change (RingHom.comp (HomogeneousLocalization.fromZeroRingHom gr.{u} M) c0).Flat
    apply flat_of_inj
    intro a b h
    have hab := congrArg ρ h
    change algebraMap A (Localization M) (MvPolynomial.C a) =
        algebraMap A (Localization M) (MvPolynomial.C b) at hab
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M (Localization M)).mp hab
    have hc0 : (c : A.{u}) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hM c.2)
    exact MvPolynomial.C_injective (Fin 2) R (mul_left_cancel₀ hc0 hc)
  exact HasRingHomProperty.appTop (Q := @RingHom.Flat) (@Flat) _ h

set_option maxHeartbeats 250000 in
lemma p_mem (x : P.{u}) (a : R.{u}) :
    a ∈ (p x).asIdeal ↔ MvPolynomial.C a ∈ x.asHomogeneousIdeal := by
  let q : Pj.{u} ⟶ Proj.basicOpen gr.{u} 1 :=
    Pj.{u}.topIso.inv ≫ (Pj.{u}.isoOfEq (Proj.basicOpen_one gr.{u})).inv
  let x' := q x
  let z : HomogeneousLocalization.NumDenSameDeg gr.{u} (Submonoid.powers (1 : A)) :=
    ⟨0, c0 a, 1, Submonoid.one_mem _⟩
  let m := Proj.basicOpenToSpec gr.{u} (1 : A.{u})
  let zz := HomogeneousLocalization.mk z
  change zz ∈ (m x').asIdeal ↔ _
  let n := ProjectiveSpectrum.Proj.toSpec gr.{u} (1 : A.{u})
  have hleft : (m x').asIdeal = ((ConcreteCategory.hom n.base) x').asIdeal := by
    rfl
  let U := Proj.basicOpen gr.{u} (1 : A.{u})
  have hq : q ≫ U.ι = 𝟙 Pj.{u} := by
    unfold q U
    rw [Category.assoc, Scheme.isoOfEq_inv_ι]
    exact Pj.{u}.topIso.inv_hom_id
  let xS : ↥Pj.{u} := x
  have hright : (show P.{u} from U.ι x') = x := by
    change U.ι (q xS) = xS
    rw [← Scheme.Hom.comp_apply q U.ι xS, hq]
    rfl
  rw [hleft]
  refine (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply gr.{u} x' z).trans ?_
  change MvPolynomial.C a ∈ (show P.{u} from U.ι x').asHomogeneousIdeal ↔ _
  rw [hright]

lemma f_mem (x : P) (a : R) :
    a ∈ (f x).asIdeal ↔ MvPolynomial.C (sq a) ∈ x.asHomogeneousIdeal := by
  change sq a ∈ (p x).asIdeal ↔ _
  exact p_mem x (sq a)

def pointOfMap {S : Type u} [CommRing S] [IsDomain S]
    (φ : A.{u} →+* MvPolynomial (Fin 2) S)
    (hdeg : ∀ {i a}, a ∈ gr i → (φ a).IsHomogeneous i)
    (hφ : φ (MvPolynomial.X 0) ≠ 0) : P.{u} := by
  let ψ : gr →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin 2) S := ⟨φ, hdeg⟩
  refine ⟨HomogeneousIdeal.comap ψ ⊥, ?_, ?_⟩
  · rw [HomogeneousIdeal.toIdeal_comap]
    change (Ideal.comap φ (⊥ : Ideal (MvPolynomial (Fin 2) S))).IsPrime
    exact Ideal.IsPrime.comap φ
  · intro h
    exact hφ (Ideal.mem_bot.mp (h (X_irrelevant 0)))

def origin : P.{u} := by
  refine ⟨⊥, Ideal.isPrime_bot, ?_⟩
  intro h
  exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (h (X_irrelevant 0)))

def closedLift (c : K.{u}) : P :=
  pointOfMap (MvPolynomial.map (Polynomial.evalRingHom c)) (fun ha => ha.map _)
    (by
      change MvPolynomial.map (Polynomial.evalRingHom c) (MvPolynomial.X 0) ≠ 0
      rw [MvPolynomial.map_X]
      exact MvPolynomial.X_ne_zero _)

lemma proj_spec_mem (x : P) (a : R) (hx : f x = baseGeneric) :
    MvPolynomial.C a ∈ x.asHomogeneousIdeal ↔ a = 0 := by
  letI : Algebra R R := sq.toAlgebra
  have hInt : Algebra.IsIntegral R R := sq_integral
  have h : Ideal.comap (MvPolynomial.C : R →+* A) x.asHomogeneousIdeal.toIdeal = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := R)
    ext b
    change MvPolynomial.C (sq b) ∈ x.asHomogeneousIdeal ↔ b ∈ (⊥ : Ideal R)
    rw [← f_mem, hx]
    rfl
  change a ∈ Ideal.comap (MvPolynomial.C : R →+* A) x.asHomogeneousIdeal.toIdeal ↔ a = 0
  rw [h, Ideal.mem_bot]

abbrev T := MvPolynomial (Fin 2) (FractionRing R.{u})
abbrev M := Submonoid.map (MvPolynomial.C : R.{u} →+* A.{u}) (nonZeroDivisors R.{u})

instance : Algebra A.{u} T.{u} :=
  MvPolynomial.algebraMvPolynomial

instance : IsLocalization M.{u} T.{u} := MvPolynomial.isLocalization _ _

def projPrime (x : P) : PrimeSpectrum A := ⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩

def vertex : PrimeSpectrum A.{u} :=
  ⟨RingHom.ker MvPolynomial.constantCoeff, RingHom.ker_isPrime _⟩

lemma irrelevant_le_vertex :
    (HomogeneousIdeal.irrelevant gr.{u}).toIdeal ≤ vertex.{u}.asIdeal := by
  intro a ha
  have hz := (HomogeneousIdeal.mem_irrelevant_iff gr a).1 ha
  rw [proj_zero_component] at hz
  change MvPolynomial.constantCoeff a = 0
  exact MvPolynomial.C_injective (Fin 2) R (by simpa using hz)

lemma projPrime_lt_vertex (x : P) (hx : f x = baseGeneric) : projPrime x < vertex := by
  apply lt_of_le_not_ge
  · intro a ha
    have hz := (x.asHomogeneousIdeal.isHomogeneous.mem_iff gr).1 ha 0
    change (GradedRing.proj gr 0) a ∈ x.asHomogeneousIdeal at hz
    rw [proj_zero_component, proj_spec_mem x _ hx] at hz
    exact hz
  · intro contra
    exact x.not_irrelevant_le (irrelevant_le_vertex.trans contra)

lemma projPrime_disjoint (x : P) (hx : f x = baseGeneric) :
    Disjoint (M : Set A) (projPrime x).asIdeal := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ((proj_spec_mem x a hx).1 h)

lemma vertex_disjoint :
    Disjoint (M.{u} : Set A.{u}) vertex.{u}.asIdeal := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ h
  apply (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  change MvPolynomial.constantCoeff (MvPolynomial.C a) = 0 at h
  simpa using h

def localizeOrder : {q : PrimeSpectrum A.{u} // Disjoint (M.{u} : Set A.{u}) q.asIdeal} ≃o
    PrimeSpectrum T.{u} := (IsLocalization.primeSpectrumOrderIso M T).symm

lemma ring_dim : Order.krullDim (PrimeSpectrum T.{u}) = 2 := by
  change ringKrullDim T.{u} = 2
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

def splitPoint : PrimeSpectrum R.{u} :=
  ⟨RingHom.ker (Polynomial.evalRingHom 1), RingHom.ker_isPrime _⟩

lemma splitPoint_closed :
    IsClosed ({splitPoint.{u}} : Set (Spec (CommRingCat.of R.{u}))) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal splitPoint).mpr
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨Polynomial.C c, by simp⟩

lemma mem_closedLift (c : K.{u}) (a : R.{u}) :
    a ∈ (p (closedLift c)).asIdeal ↔ a.eval c = 0 := by
  rw [p_mem]
  change MvPolynomial.map (Polynomial.evalRingHom c) (MvPolynomial.C a) ∈ (⊥ : Ideal _) ↔ _
  rw [MvPolynomial.map_C, Ideal.mem_bot]
  exact ⟨fun h => MvPolynomial.C_injective (Fin 2) K (by simpa using h),
    fun h => by change MvPolynomial.C (a.eval c) = 0; simp [h]⟩

lemma lift_to_split (c : K.{u}) (hc : c ^ 2 = 1) : f (closedLift c) = splitPoint := by
  apply PrimeSpectrum.ext
  ext a
  change sq a ∈ (p (closedLift c)).asIdeal ↔ a.eval 1 = 0
  rw [mem_closedLift]
  change (Polynomial.expand K 2 a).eval c = 0 ↔ _
  rw [Polynomial.expand_eval, hc]

lemma lifted_ne {a b : K.{u}} (h : a.down ≠ b.down) : a ≠ b :=
  fun hab => h (congrArg ULift.down hab)

lemma split_disconnected : ¬ ConnectedSpace ↥(f.fiber splitPoint.{u}) := by
  intro hc
  letI : ConnectedSpace ↥(f.fiber splitPoint.{u}) := hc
  let j : ↥(f.fiber splitPoint) → PrimeSpectrum R := fun x => (f.fiberι splitPoint ≫ p) x
  let U := PrimeSpectrum.basicOpen (Polynomial.X - 1 : R.{u})
  let V := PrimeSpectrum.basicOpen (Polynomial.X + 1 : R.{u})
  have hj : Continuous j := (f.fiberι splitPoint ≫ p).continuous
  have hp := isPreconnected_range hj
  have hcover : Set.range j ⊆ (U : Set _) ∪ V := by
    rintro z ⟨x, rfl⟩
    change _ ∉ (j x).asIdeal ∨ _ ∉ (j x).asIdeal
    by_contra! h
    have hh := Ideal.sub_mem (j x).asIdeal h.2 h.1
    have htwo : (2 : K.{u}) ≠ 0 := by
      apply lifted_ne
      change (2 : ℚ) ≠ 0
      norm_num
    have heq : (Polynomial.X + 1 : R.{u}) - (Polynomial.X - 1) = Polynomial.C 2 := by
      rw [map_ofNat]
      ring
    rw [heq] at hh
    exact (j x).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hh (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr htwo)))
  have hhit (c : K.{u}) (hc : c ^ 2 = 1) :
      p (closedLift c) ∈ Set.range j := by
    refine ⟨(f.fiberHomeo splitPoint).symm ⟨closedLift c, lift_to_split c hc⟩, ?_⟩
    change p ((f.fiberHomeo splitPoint) ((f.fiberHomeo splitPoint).symm _)).val = _
    rw [Homeomorph.apply_symm_apply]
  have hU : (Set.range j ∩ U).Nonempty := by
    refine ⟨p (closedLift (-1)), hhit (-1) (by ring), ?_⟩
    change Polynomial.X - 1 ∉ (p (closedLift (-1))).asIdeal
    rw [mem_closedLift, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    apply lifted_ne
    change (-1 : ℚ) - 1 ≠ 0
    norm_num
  have hV : (Set.range j ∩ V).Nonempty := by
    refine ⟨p (closedLift 1), hhit 1 (by ring), ?_⟩
    change Polynomial.X + 1 ∉ (p (closedLift 1)).asIdeal
    rw [mem_closedLift, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    apply lifted_ne
    change (1 : ℚ) + 1 ≠ 0
    norm_num
  obtain ⟨z, ⟨x, rfl⟩, hu, hv⟩ := hp U V U.isOpen V.isOpen hcover hU hV
  have hx : f (f.fiberι splitPoint x) = splitPoint :=
    ((f.fiberHomeo splitPoint) x).property
  have hroot : Polynomial.X - 1 ∈ (f (f.fiberι splitPoint x)).asIdeal := by
    rw [hx]
    change (Polynomial.X - 1 : R).eval 1 = 0
    simp
  change sq (Polynomial.X - 1) ∈ (j x).asIdeal at hroot
  rw [map_sub, sq_X, map_one, show (Polynomial.X ^ 2 - 1 : R) =
    (Polynomial.X - 1) * (Polynomial.X + 1) by ring] at hroot
  rcases (j x).isPrime.mem_or_mem hroot with h | h
  · exact hu h
  · exact hv h

abbrev η := genericPoint ↥(Spec (CommRingCat.of R.{u}))
abbrev F := ↥(f.fiber η.{u})

lemma η_eq : η.{u} = baseGeneric := genericPoint_eq_bot_of_affine _

lemma fiber_at_η (x : F.{u}) : f (f.fiberι η x) = baseGeneric :=
  ((f.fiberHomeo η) x).property.trans η_eq

lemma proj_specializes {a b : P.{u}} :
    a ⤳ b ↔ projPrime a ≤ projPrime b := by
  rw [specializes_iff_mem_closure, ← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.vanishingIdeal_singleton]
  rfl

lemma fiber_specializes {a b : F.{u}} :
    a ⤳ b ↔ projPrime (f.fiberι η a) ≤ projPrime (f.fiberι η b) := by
  exact ((Topology.IsEmbedding.subtypeVal).comp
    (f.fiberHomeo η).isEmbedding).isInducing.specializes_iff.symm.trans
      (proj_specializes (a := f.fiberι η a) (b := f.fiberι η b))

def liftGeneric (x : P.{u}) (hx : f x = baseGeneric) : F.{u} :=
  (f.fiberHomeo η).symm ⟨x, hx.trans η_eq.symm⟩

lemma liftGeneric_apply (x : P.{u}) (hx : f x = baseGeneric) :
    f.fiberι η (liftGeneric x hx) = x := by
  change ((f.fiberHomeo η) ((f.fiberHomeo η).symm _)).val = _
  rw [Homeomorph.apply_symm_apply]

lemma origin_over_generic : f origin.{u} = baseGeneric := by
  apply PrimeSpectrum.ext
  ext a
  rw [f_mem]
  change MvPolynomial.C (sq a) = 0 ↔ a = 0
  exact ⟨fun h => sq_inj (by simpa using MvPolynomial.C_injective (Fin 2) R (by simpa using h)),
    fun h => by simp [h]⟩

lemma generic_irreducible : IrreducibleSpace F.{u} := by
  let a := liftGeneric origin origin_over_generic
  have ha (b : F) : a ⤳ b := by
    apply fiber_specializes.2
    rw [liftGeneric_apply]
    change (⊥ : PrimeSpectrum A) ≤ _
    exact bot_le
  have hd : closure ({a} : Set F) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    exact specializes_iff_mem_closure.1 (ha b)
  have hirr : IsIrreducible (Set.univ : Set F) := hd ▸ isIrreducible_singleton.closure
  have : PreirreducibleSpace F := ⟨hirr.2⟩
  exact ⟨⟨a⟩⟩

abbrev IC := TopologicalSpace.IrreducibleCloseds F.{u}

lemma gp_exists (Z : IC.{u}) : ∃ x : F, IsGenericPoint x (Z : Set F) := by
  exact QuasiSober.sober Z.isIrreducible Z.isClosed

def gp (Z : IC.{u}) : F.{u} := Classical.choose (gp_exists Z)

lemma gp_spec (Z : IC.{u}) : IsGenericPoint (gp Z) (Z : Set F) :=
  Classical.choose_spec (gp_exists Z)

def projOf (Z : IC.{u}) : P.{u} := f.fiberι η (gp Z)

lemma projOf_lt {Z W : IC.{u}} (h : Z < W) : projPrime (projOf W) < projPrime (projOf Z) := by
  apply lt_of_le_not_ge
  · apply fiber_specializes.1
    exact (gp_spec W).specializes_iff_mem.2 (h.le (gp_spec Z).mem)
  · intro hn
    apply h.not_ge
    have hs := fiber_specializes.2 hn
    change (W : Set F) ⊆ (Z : Set F)
    rw [← (gp_spec W).def, ← (gp_spec Z).def]
    exact hs.closure_subset

set_option maxHeartbeats 250000 in
lemma generic_dim_le : topologicalKrullDim F.{u} ≤ 1 := by
  change Order.krullDim IC.{u} ≤ 1
  apply Order.krullDim_le_one_iff.2
  intro b
  by_cases hb : IsMin b
  · exact Or.inl hb
  · right
    rw [isMax_iff_forall_not_lt]
    intro c hbc
    rw [isMin_iff_forall_not_lt] at hb
    push Not at hb
    obtain ⟨a, hab⟩ := hb
    let j (Z : IC) := localizeOrder ⟨projPrime (projOf Z), projPrime_disjoint _ (fiber_at_η _)⟩
    let v := localizeOrder ⟨vertex, vertex_disjoint⟩
    have hcb : j c < j b := localizeOrder.strictMono (projOf_lt hbc)
    have hba : j b < j a := localizeOrder.strictMono (projOf_lt hab)
    have hav : j a < v := localizeOrder.strictMono (projPrime_lt_vertex _ (fiber_at_η _))
    let l₀ : LTSeries (PrimeSpectrum T) := RelSeries.singleton _ (j c)
    let l₁ := l₀.snoc (j b) hcb
    let l₂ := l₁.snoc (j a) hba
    let l₃ := l₂.snoc v hav
    have h₃ := Order.LTSeries.length_le_krullDim l₃
    rw [ring_dim, show l₃.length = 3 by rfl] at h₃
    have h₂ : (3 : WithBot ℕ∞) ≤ 2 := h₃
    exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) h₂

def squash : A.{u} →ₐ[R.{u}] A.{u} := MvPolynomial.rename fun _ => 0

def squashGraded : gr.{u} →+*ᵍ gr.{u} :=
  ⟨squash.toRingHom, by
    intro i a ha
    change MvPolynomial.IsHomogeneous a i at ha
    have hre : (∑ d ∈ a.support, MvPolynomial.monomial d (a.coeff d)) = a :=
      MvPolynomial.support_sum_monomial_coeff a
    rw [← hre, map_sum]
    apply (gr i).sum_mem
    intro d hd
    change (MvPolynomial.rename (fun _ : Fin 2 => (0 : Fin 2))
      (MvPolynomial.monomial d (a.coeff d))).IsHomogeneous i
    rw [MvPolynomial.rename_monomial]
    have hd' := ha (MvPolynomial.mem_support_iff.mp hd)
    have hdeg : Finsupp.degree d = i := by
      rwa [Finsupp.degree_eq_weight_one]
    exact MvPolynomial.isHomogeneous_monomial _ ((Finsupp.degree_mapDomain _ _).trans hdeg)⟩

def axisPoint : P.{u} :=
  pointOfMap squash.toRingHom (fun ha => squashGraded.map_mem ha) (by
    change squash (MvPolynomial.X 0) ≠ 0
    simp [squash])

lemma axis_over_generic : f axisPoint.{u} = baseGeneric := by
  apply PrimeSpectrum.ext
  ext a
  rw [f_mem]
  change squash (MvPolynomial.C (sq a)) = 0 ↔ a = 0
  rw [show squash (MvPolynomial.C (sq a)) = MvPolynomial.C (sq a) by simp [squash]]
  exact ⟨fun h => sq_inj (by simpa using MvPolynomial.C_injective (Fin 2) R (by simpa using h)),
    fun h => by simp [h]⟩

lemma axis_nonzero : projPrime origin.{u} < projPrime axisPoint.{u} := by
  have ho : projPrime origin.{u} = (⊥ : PrimeSpectrum A.{u}) := rfl
  rw [ho]
  apply lt_of_le_not_ge bot_le
  intro hn
  have hm : MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 ∈ (projPrime axisPoint).asIdeal := by
    change squash (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) = 0
    simp [squash]
  have hz : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 : A) = 0 := Ideal.mem_bot.mp (hn hm)
  exact (MvPolynomial.X_injective (R := R)).ne (by decide) (sub_eq_zero.mp hz)

def icClosure (x : F.{u}) : IC.{u} :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

lemma generic_dim_ge : 1 ≤ topologicalKrullDim F.{u} := by
  let a := liftGeneric origin origin_over_generic
  let b := liftGeneric axisPoint axis_over_generic
  have hab : projPrime (f.fiberι η a) < projPrime (f.fiberι η b) := by
    rw [liftGeneric_apply, liftGeneric_apply]
    exact axis_nonzero
  have hlt : icClosure b < icClosure a := by
    apply lt_of_le_not_ge
    · exact (fiber_specializes.2 hab.le).closure_subset
    · intro h
      have hh : a ∈ closure ({b} : Set F) := h (subset_closure (Set.mem_singleton _))
      exact hab.not_ge (fiber_specializes.1 (specializes_iff_mem_closure.2 hh))
  let l₀ : LTSeries IC.{u} := RelSeries.singleton _ (icClosure b)
  let l₁ := l₀.snoc (icClosure a) hlt
  exact Order.LTSeries.length_le_krullDim l₁

lemma s_finiteType : LocallyOfFiniteType s := by
  unfold s
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (Q := @RingHom.FiniteType)).2
  change (Polynomial.C : K →+* R).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

lemma noethP : AlgebraicGeometry.IsNoetherian Pj := by
  have : CompactSpace ↥Pj := QuasiCompact.compactSpace_of_compactSpace f
  have h : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian Pj := LocallyOfFiniteType.isLocallyNoetherian f
  exact AlgebraicGeometry.IsNoetherian.mk

end MO201016

open MO201016 in
theorem OMA.disproof : ¬ (@OMA.S_mo_201016.claim) := by
  intro h
  have hp : Flat p := proj_flat
  have hf : Flat f := by
    dsimp [f]
    infer_instance
  have hs : LocallyOfFiniteType s := s_finiteType
  exact split_disconnected
    (h K Pj (Spec (CommRingCat.of R)) f s hf inferInstance noethP inferInstance
      inferInstance inferInstance hs inferInstance generic_irreducible
      (le_antisymm generic_dim_le generic_dim_ge) splitPoint splitPoint_closed)
