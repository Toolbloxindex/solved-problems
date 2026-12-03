module

public import Mathlib

/-!
# A finite morphism that cannot be extended from a dense open

A finite surjection onto a quasi-compact dense open subscheme need not arise by pulling back a finite morphism over the ambient scheme.

Mathematical source: https://mathoverflow.net/questions/178185
-/

@[expose] public section

namespace OMA.S_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (S : Scheme.{u}) (U : S.Opens),
      (IsCompact (U : Set S) →
        (Dense (U : Set S) →
          ∀ (X : Scheme.{u}) (f : X ⟶ U.toScheme),
            (IsFinite f →
              (AlgebraicGeometry.Surjective f →
                ∃ (Y : Scheme.{u}) (g : Y ⟶ S),
                  IsFinite g ∧ Nonempty (Over.mk (pullback.snd g U.ι) ≅ Over.mk f)))))

end OMA.S_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Mo178185

universe u

theorem uniform_power {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] (p : R)
    (h : ∀ a : A, ∃ k : ℕ, ∃ r : R, p ^ k • a = algebraMap R A r) :
    ∃ k : ℕ, ∀ a : A, ∃ r : R, p ^ k • a = algebraMap R A r := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  classical
  choose k r hkr using h
  let N := ∑ x ∈ s, k x
  let L : A →ₗ[R] A := p ^ N • LinearMap.id
  let M : Submodule R A := (Algebra.linearMap R A).range.comap L
  have hspan : Submodule.span R (s : Set A) ≤ M := by
    apply Submodule.span_le.mpr
    intro x hx
    have hk : k x ≤ N := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) hx
    change ∃ t : R, algebraMap R A t = p ^ N • x
    refine ⟨p ^ (N - k x) * r x, ?_⟩
    rw [map_mul, ← Algebra.smul_def, ← hkr]
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨N, fun a => ?_⟩
  have ha : a ∈ M := hspan (hs.ge (Submodule.mem_top : a ∈ (⊤ : Submodule R A)))
  change ∃ t : R, algebraMap R A t = p ^ N • a at ha
  obtain ⟨t, ht⟩ := ha
  exact ⟨t, ht.symm⟩

abbrev Factor (n : ℕ) := ZMod (2 ^ (n + 1))

abbrev R := ∀ n : ℕ, ULift.{u} (Factor n)

def p : R := fun _ => ⟨2⟩

def e (n : ℕ) : R := fun i => if i = n then 1 else 0

theorem pow_ne_zero (n : ℕ) : (2 : Factor n) ^ n ≠ 0 := by
  intro h
  have hz : ((↑((2 : ℤ) ^ n)) : Factor n) = 0 := by
    simpa using h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n) (2 ^ (n + 1))).mp hz
  have hd' : 2 ^ (n + 1) ∣ 2 ^ n := by exact_mod_cast hd
  have hh := Nat.le_of_dvd (by positivity : 0 < 2 ^ n) hd'
  rw [pow_succ] at hh
  have hp : 0 < 2 ^ n := by positivity
  omega

theorem p_pow_ne_zero (n : ℕ) : (p.{u} n) ^ n ≠ 0 :=
  fun h => pow_ne_zero n (congrArg ULift.down h)

theorem p_pow_factor_zero (n : ℕ) : (p.{u} n) ^ (n + 1) = 0 := by
  apply ULift.ext
  change (2 : Factor n) ^ (n + 1) = 0
  calc
    (2 : Factor n) ^ (n + 1) = (↑((2 : ℕ) ^ (n + 1)) : Factor n) := (Nat.cast_pow _ _).symm
    _ = 0 := ZMod.natCast_self _

theorem power_lift {R A Rp Ap : Type*} [CommRing R] [CommRing A] [CommRing Rp]
    [CommRing Ap] [Algebra R A] [Algebra R Rp] [Algebra A Ap] (p : R)
    [IsLocalization.Away p Rp] [IsLocalization.Away (algebraMap R A p) Ap]
    (q : Rp →+* Ap) (hq : Function.Surjective q)
    (comm : ∀ r : R, q (algebraMap R Rp r) = algebraMap A Ap (algebraMap R A r))
    (a : A) : ∃ k : ℕ, ∃ r : R, p ^ k • a = algebraMap R A r := by
  obtain ⟨b, hb⟩ := hq (algebraMap A Ap a)
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj p b
  have heq : algebraMap A Ap (algebraMap R A p ^ n * a) =
      algebraMap A Ap (algebraMap R A r) := by
    have hm := congrArg q hr
    rw [map_mul, map_pow, hb, comm, comm] at hm
    simpa only [map_mul, map_pow, mul_comm] using hm
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (algebraMap R A p) heq
  refine ⟨k + n, p ^ k * r, ?_⟩
  simpa only [Algebra.smul_def, map_mul, map_pow, pow_add, mul_assoc] using hk

theorem idempotent_localization_surjective {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {e : R} [IsLocalization.Away e L] (he : e * e = e) :
    Function.Surjective (algebraMap R L) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := L) e
  obtain ⟨u, hu⟩ := hu
  have hu' : (u : L) * u = u := by
    rw [hu, ← map_mul, he]
  have h1 : algebraMap R L e = 1 := by
    rw [← hu]
    calc
      (u : L) = (↑u⁻¹ : L) * ((u : L) * u) := by simp [← mul_assoc]
      _ = 1 := by rw [hu']; simp
  intro b
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj e b
  exact ⟨a, by simpa [h1] using ha.symm⟩

theorem factor_nilpotent_dvd (n : ℕ) {a : Factor n} (ha : IsNilpotent a) :
    ∃ b : Factor n, a = 2 * b := by
  have hv : (a.val : Factor n) = a := ZMod.natCast_zmod_val a
  by_cases hd : 2 ∣ a.val
  · obtain ⟨m, hm⟩ := hd
    refine ⟨(m : Factor n), ?_⟩
    calc
      a = (a.val : Factor n) := hv.symm
      _ = 2 * (m : Factor n) := by rw [hm, Nat.cast_mul]; rfl
  · have hc : Nat.Coprime 2 a.val := Nat.prime_two.coprime_iff_not_dvd.mpr hd
    have hu := (ZMod.isUnit_iff_coprime a.val (2 ^ (n + 1))).mpr (hc.symm.pow_right _)
    rw [hv] at hu
    obtain ⟨k, hk⟩ := ha
    have H : (1 : Factor n) ≠ 0 := by
      intro h
      apply pow_ne_zero n
      calc
        (2 : Factor n) ^ n = (2 : Factor n) ^ n * 1 := (mul_one _).symm
        _ = 0 := by rw [h, mul_zero]
    letI : Nontrivial (Factor n) := ⟨⟨1, 0, H⟩⟩
    exact False.elim ((hu.pow k).ne_zero hk)

noncomputable section

abbrev A : Scheme.{u} := Spec (CommRingCat.of R.{u})

abbrev basic (a : R) : A.Opens := PrimeSpectrum.basicOpen a

def coord : A.Opens := ⨆ n, basic (e n)

theorem e_mul_e (n : ℕ) : e n * e n = e n := by
  funext i
  by_cases h : i = n <;> simp [e, h]

theorem coord_disj : Disjoint (basic p.{u}) coord := by
  rw [disjoint_iff_inf_le]
  intro x hx
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.mp hx.2
  have hm : IsNilpotent (p.{u} * e n) := by
    refine ⟨n + 1, ?_⟩
    funext i
    change (p i * e n i) ^ (n + 1) = 0
    by_cases h : i = n
    · subst i
      simpa [e] using p_pow_factor_zero n
    · simp [e, h]
  have hbot : basic (p * e n) = ⊥ := (PrimeSpectrum.basicOpen_eq_bot_iff _).mpr hm
  have H : x ∈ basic (p * e n) := by
    change x ∈ (PrimeSpectrum.basicOpen (p * e n))
    rw [PrimeSpectrum.basicOpen_mul]
    exact ⟨hx.1, hn⟩
  rwa [hbot] at H

theorem dense_coord_away : Dense ((coord ⊔ basic p : A.{u}.Opens) : Set A) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨x, hx⟩ := hWne
  obtain ⟨_, ⟨a, rfl⟩, hxa, haW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hW
  by_contra hm
  have vanish (b : R) (hb : basic b ≤ coord ⊔ basic p) : IsNilpotent (a * b) := by
    apply (PrimeSpectrum.basicOpen_eq_bot_iff _).mp
    rw [PrimeSpectrum.basicOpen_mul]
    apply le_antisymm _ bot_le
    intro y hy
    exact False.elim (hm ⟨y, haW hy.1, hb hy.2⟩)
  obtain ⟨k, hk⟩ := vanish p le_sup_right
  have hnil (i : ℕ) : IsNilpotent (a i) := by
    obtain ⟨j, hj⟩ := vanish (e i) ((le_iSup (fun n => basic (e n)) i).trans le_sup_left)
    refine ⟨j, ?_⟩
    have hi : (a i * e i i)^j = 0 := congrFun hj i
    simpa [e] using hi
  have ha0 : a ^ (k + k) = 0 := by
    funext i
    change (a i) ^ (k + k) = 0
    obtain ⟨j, hj⟩ := hnil i
    have H : IsNilpotent (a i).down := ⟨j, congrArg ULift.down hj⟩
    obtain ⟨b0, hb0⟩ := factor_nilpotent_dvd i H
    let b : ULift.{u} (Factor i) := ⟨b0⟩
    have hb : a i = p i * b := ULift.ext hb0
    have hi : (a i * p i)^k = 0 := congrFun hk i
    calc
      (a i) ^ (k + k) = (a i) ^ k * (p i * b) ^ k := by
        rw [pow_add, ← hb]
      _ = (a i * p i)^k * b^k := by simp only [mul_pow, mul_assoc]
      _ = 0 := by simp [hi]
  have he := (PrimeSpectrum.basicOpen_eq_bot_iff a).mpr ⟨k+k, ha0⟩
  have hxa' : x ∈ basic a := hxa
  have he' : basic a = ⊥ := he
  rw [he'] at hxa'
  exact hxa' 

def Diag (A : Scheme.{u}) (C : A.Opens) : Bool → Bool → Scheme.{u}
  | false, false => A
  | true, true => A
  | false, true => C.toScheme
  | true, false => C.toScheme

def inc {A : Scheme.{u}} (C : A.Opens) :
    (i j : Bool) → Diag A C i j ⟶ A
  | false, false => 𝟙 A
  | true, true => 𝟙 A
  | false, true => C.ι
  | true, false => C.ι

instance {A : Scheme.{u}} (C : A.Opens) (i j : Bool) : IsOpenImmersion (inc C i j) := by
  cases i <;> cases j
  · change IsOpenImmersion (𝟙 A)
    infer_instance
  · change IsOpenImmersion C.ι
    infer_instance
  · change IsOpenImmersion C.ι
    infer_instance
  · change IsOpenImmersion (𝟙 A)
    infer_instance

def swap {A : Scheme.{u}} (C : A.Opens) :
    (i j : Bool) → Diag A C i j ⟶ Diag A C j i
  | false, false => 𝟙 A
  | true, true => 𝟙 A
  | false, true => 𝟙 C.toScheme
  | true, false => 𝟙 C.toScheme

theorem swap_inc {A : Scheme.{u}} (C : A.Opens) (i j : Bool) :
    swap C i j ≫ inc C j i = inc C i j := by
  cases i <;> cases j <;> exact Category.id_comp _

def transitionFst {A : Scheme.{u}} (C : A.Opens) :
    (i j k : Bool) → pullback (inc C i j) (inc C i k) ⟶ Diag A C j k
  | false, false, false => pullback.fst _ _
  | false, false, true => pullback.snd _ _
  | false, true, false => pullback.fst _ _
  | false, true, true => pullback.fst _ _ ≫ C.ι
  | true, false, false => pullback.fst _ _ ≫ C.ι
  | true, false, true => pullback.fst _ _
  | true, true, false => pullback.snd _ _
  | true, true, true => pullback.fst _ _

theorem transitionFst_inc {A : Scheme.{u}} (C : A.Opens) (i j k : Bool) :
    transitionFst C i j k ≫ inc C j k = pullback.fst (inc C i j) (inc C i k) ≫ inc C i j := by
  cases i <;> cases j <;> cases k <;> simp only [transitionFst, inc]
  all_goals
    first | rfl | exact (pullback.condition (f := 𝟙 A) (g := C.ι)).symm

def transition {A : Scheme.{u}} (C : A.Opens) (i j k : Bool) :
    pullback (inc C i j) (inc C i k) ⟶ pullback (inc C j k) (inc C j i) :=
  pullback.lift (transitionFst C i j k) (pullback.fst _ _ ≫ swap C i j) (by
    rw [transitionFst_inc, Category.assoc, swap_inc])

theorem transition_base {A : Scheme.{u}} (C : A.Opens) (i j k : Bool) :
    transition C i j k ≫ pullback.fst _ _ ≫ inc C j k = pullback.fst _ _ ≫ inc C i j := by
  rw [← Category.assoc, transition, pullback.lift_fst, transitionFst_inc]

def double {A : Scheme.{u}} (C : A.Opens) : Scheme.GlueData.{u} where
  J := ULift.{u} Bool
  U := fun _ => A
  V := fun ij => Diag A C ij.1.down ij.2.down
  f := fun i j => inc C i.down j.down
  f_id i := by
    obtain ⟨i⟩ := i
    cases i <;> change IsIso (𝟙 A) <;> infer_instance
  t := fun i j => swap C i.down j.down
  t_id i := by obtain ⟨i⟩ := i; cases i <;> rfl
  t' := fun i j k => transition C i.down j.down k.down
  t_fac i j k := by apply pullback.lift_snd
  cocycle i j k := by
    change transition C i.down j.down k.down ≫ transition C j.down k.down i.down ≫
      transition C k.down i.down j.down = 𝟙 _
    apply (cancel_mono (pullback.fst (inc C i.down j.down) (inc C i.down k.down) ≫
      inc C i.down j.down)).mp
    simp only [Category.assoc, transition_base, Category.id_comp]
  f_open := fun _ _ => inferInstance

abbrev glue : Scheme.GlueData.{u} := double coord

abbrev S : Scheme.{u} := glue.glued

abbrev leftChart : A ⟶ S.{u} := glue.ι ⟨false⟩

abbrev rightChart : A ⟶ S.{u} := glue.ι ⟨true⟩

instance : IsOpenImmersion leftChart.{u} := glue.ι_isOpenImmersion ⟨false⟩

instance : IsOpenImmersion rightChart.{u} := glue.ι_isOpenImmersion ⟨true⟩

abbrev P : A.Opens := basic p

abbrev awayChart : P.toScheme ⟶ S := P.ι ≫ leftChart

instance : IsOpenImmersion awayChart.{u} := IsOpenImmersion.comp P.ι leftChart

def U : S.{u}.Opens := rightChart.opensRange ⊔ awayChart.opensRange

theorem coord_agree {V : A.Opens} (h : V ≤ coord) : V.ι ≫ leftChart = V.ι ≫ rightChart := by
  let j := IsOpenImmersion.lift coord.ι V.ι (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, h x.2⟩, rfl⟩)
  have hj : j ≫ coord.ι = V.ι := IsOpenImmersion.lift_fac _ _ _
  have hh : coord.ι ≫ leftChart = coord.ι ≫ rightChart := by
    have H := (glue.glue_condition ⟨false⟩ ⟨true⟩).symm
    change coord.ι ≫ leftChart = 𝟙 _ ≫ coord.ι ≫ rightChart at H
    simpa only [Category.id_comp] using H
  rw [← hj, Category.assoc, hh, ← Category.assoc]

theorem charts_disjoint : Disjoint (Set.range ⇑rightChart.{u}) (Set.range ⇑awayChart) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨y, hy⟩
  have he : leftChart (P.ι y) = rightChart z := hy
  obtain ⟨t, ht, _⟩ := (glue.ι_eq_iff ⟨false⟩ ⟨true⟩ (P.ι y) z).mp he
  change coord.ι t = P.ι y at ht
  have hC : (P.ι y) ∈ coord := ht ▸ t.2
  exact (disjoint_iff_inf_le.mp coord_disj) ⟨y.2, hC⟩

theorem U_set : (U : Set S.{u}) = Set.range ⇑rightChart ∪ Set.range ⇑awayChart := by
  change (rightChart.opensRange : Set S) ∪ (awayChart.opensRange : Set S) = _
  rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange]

def inRight : A.{u} ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι rightChart (by
    rintro _ ⟨x, rfl⟩
    have h : rightChart x ∈ U := by rw [← SetLike.mem_coe, U_set]; exact Or.inl ⟨x,rfl⟩
    exact ⟨⟨rightChart x,h⟩, rfl⟩)

def inAway : P.{u}.toScheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι awayChart (by
    rintro _ ⟨x, rfl⟩
    have h : awayChart x ∈ U := by rw [← SetLike.mem_coe, U_set]; exact Or.inr ⟨x,rfl⟩
    exact ⟨⟨awayChart x,h⟩, rfl⟩)

theorem inRight_fac : inRight.{u} ≫ U.ι = rightChart :=
  IsOpenImmersion.lift_fac _ _ _

theorem inAway_fac : inAway.{u} ≫ U.ι = P.ι ≫ leftChart :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion inRight.{u} := by
  letI : IsOpenImmersion (inRight.{u} ≫ U.ι) := inRight_fac.symm ▸
    (inferInstance : IsOpenImmersion rightChart.{u})
  exact IsOpenImmersion.of_comp inRight U.ι

instance : IsOpenImmersion inAway.{u} := by
  letI : IsOpenImmersion (inAway.{u} ≫ U.ι) := inAway_fac.symm ▸
    (inferInstance : IsOpenImmersion awayChart.{u})
  exact IsOpenImmersion.of_comp inAway U.ι

theorem inUnion_cover (x : U.toScheme) : x ∈ Set.range ⇑inRight ∨ x ∈ Set.range ⇑inAway := by
  have hx : (U.ι x) ∈ (U : Set S) := x.2
  rw [U_set] at hx
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · left
    refine ⟨y, Subtype.ext ?_⟩
    change (inRight ≫ U.ι) y = U.ι x
    rwa [inRight_fac]
  · right
    refine ⟨y, Subtype.ext ?_⟩
    change (inAway ≫ U.ι) y = U.ι x
    rwa [inAway_fac]

theorem inUnion_disjoint : Disjoint (Set.range ⇑inRight.{u}) (Set.range ⇑inAway) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  apply (Set.disjoint_left.mp charts_disjoint) (a := rightChart x) ⟨x, rfl⟩
  refine ⟨y, ?_⟩
  have hh := congrArg U.ι h
  change (inAway ≫ U.ι) y = (inRight ≫ U.ι) x at hh
  rwa [inAway_fac, inRight_fac] at hh

theorem U_compact : IsCompact (U : Set S.{u}) := by
  rw [U_set]
  refine (isCompact_range rightChart.continuous).union ?_
  have hP : IsCompact (P : Set A) := PrimeSpectrum.isCompact_basicOpen p
  convert hP.image leftChart.continuous using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y,hy⟩, rfl⟩

theorem U_dense : Dense (U : Set S.{u}) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨x, hx⟩ := hWne
  obtain ⟨⟨i⟩, y, rfl⟩ := glue.ι_jointly_surjective x
  cases i
  · obtain ⟨z, hz, hzU⟩ := (dense_iff_inter_open.mp dense_coord_away)
      (leftChart ⁻¹' W) (hW.preimage leftChart.continuous) ⟨y, hx⟩
    refine ⟨leftChart z, hz, ?_⟩
    rw [U_set]
    rcases hzU with hzC | hzP
    · left
      refine ⟨z, ?_⟩
      have hh := congrFun (congrArg (fun f : coord.toScheme ⟶ S => (f : coord.toScheme → S))
        (coord_agree (V := coord) le_rfl)) ⟨z, hzC⟩
      exact hh.symm
    · exact Or.inr ⟨⟨z, hzP⟩, rfl⟩
  · exact ⟨rightChart y, hx, U_set.symm ▸ Or.inl ⟨y, rfl⟩⟩

abbrev X : Scheme.{u} := U.toScheme ⨿ A

abbrev side₀ : U.toScheme ⟶ X.{u} := coprod.inl

abbrev side₁ : A ⟶ X.{u} := coprod.inr

abbrev f : X.{u} ⟶ U.toScheme := coprod.desc (𝟙 _) inRight

theorem left_desc : side₀.{u} ≫ f = 𝟙 U.toScheme := coprod.inl_desc _ _

theorem right_desc : side₁.{u} ≫ f = inRight := coprod.inr_desc _ _

theorem finite_f : IsFinite f.{u} := by
  have hc : IsClosed (Set.range ⇑inRight) := by
    have hc' : (Set.range ⇑inRight)ᶜ = Set.range ⇑inAway := by
      ext x
      exact ⟨fun h => (inUnion_cover x).resolve_left h,
        fun h h' => (Set.disjoint_left.mp inUnion_disjoint) h' h⟩
    rw [← isOpen_compl_iff, hc']
    exact inAway.isOpenEmbedding.isOpen_range
  letI : IsClosedImmersion inRight :=
    ⟨⟨inRight.isOpenEmbedding.isEmbedding, hc⟩⟩
  apply HasAffineProperty.coprodDesc_affineAnd (P := @IsFinite.{u}) (Q := fun f => f.Finite)
    IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop RingHom.finite_respectsIso _ _ _ (by infer_instance) (by infer_instance)
  intro R₀ R₁ R₂ _ _ _ f₀ f₁ h₀ h₁
  letI : Algebra R₀ R₁ := f₀.toAlgebra
  letI : Algebra R₀ R₂ := f₁.toAlgebra
  haveI : Module.Finite R₀ R₁ := h₀
  haveI : Module.Finite R₀ R₂ := h₁
  exact (inferInstance : Module.Finite R₀ (R₁ × R₂))

theorem surj_f : AlgebraicGeometry.Surjective f.{u} := by
  constructor
  intro x
  refine ⟨side₀ x, ?_⟩
  change (side₀ ≫ f) x = x
  exact congrFun (congrArg
    (fun m : U.{u}.toScheme ⟶ U.toScheme => (m : U.toScheme → U.toScheme)) left_desc) x

theorem side_cover {L R : Scheme.{u}} (x : ↥(L ⨿ R)) :
    x ∈ Set.range ⇑(coprod.inl : L ⟶ L ⨿ R) ∨ x ∈ Set.range ⇑(coprod.inr : R ⟶ L ⨿ R) := by
  let side₀ : L ⟶ L ⨿ R := coprod.inl
  let side₁ : R ⟶ L ⨿ R := coprod.inr
  let W : (L ⨿ R).Opens := side₀.opensRange ⊔ side₁.opensRange
  have h₀ : Set.range ⇑side₀ ⊆ Set.range ⇑W.ι := by
    rintro y ⟨z, rfl⟩
    refine ⟨⟨side₀ z, ?_⟩, rfl⟩
    apply TopologicalSpace.Opens.mem_sup.mpr
    left
    change side₀ z ∈ (side₀.opensRange : Set ↥(L ⨿ R))
    rw [Scheme.Hom.coe_opensRange]
    exact ⟨z, rfl⟩
  have h₁ : Set.range ⇑side₁ ⊆ Set.range ⇑W.ι := by
    rintro y ⟨z, rfl⟩
    refine ⟨⟨side₁ z, ?_⟩, rfl⟩
    apply TopologicalSpace.Opens.mem_sup.mpr
    right
    change side₁ z ∈ (side₁.opensRange : Set ↥(L ⨿ R))
    rw [Scheme.Hom.coe_opensRange]
    exact ⟨z, rfl⟩
  let a := IsOpenImmersion.lift W.ι side₀ h₀
  let b := IsOpenImmersion.lift W.ι side₁ h₁
  have h : coprod.desc a b ≫ W.ι = 𝟙 (L ⨿ R) := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.comp_id]
      exact IsOpenImmersion.lift_fac _ _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.comp_id]
      exact IsOpenImmersion.lift_fac _ _ _
  have hx : x ∈ W := by
    have H : (coprod.desc a b ≫ W.ι) x = x := congrFun
      (congrArg (fun m : (L ⨿ R) ⟶ (L ⨿ R) => (m : (L ⨿ R : Scheme) → (L ⨿ R : Scheme))) h) x
    exact H ▸ (coprod.desc a b x).2
  rcases TopologicalSpace.Opens.mem_sup.mp hx with hx | hx
  · left
    change x ∈ (side₀.opensRange : Set ↥(L ⨿ R)) at hx
    rwa [Scheme.Hom.coe_opensRange] at hx
  · right
    change x ∈ (side₁.opensRange : Set ↥(L ⨿ R)) at hx
    rwa [Scheme.Hom.coe_opensRange] at hx

theorem separate_sides (L R : Scheme.{u}) :
    ∃ a : Γ(L ⨿ R, ⊤), (coprod.inl : L ⟶ L ⨿ R).appTop a = 0 ∧
      (coprod.inr : R ⟶ L ⨿ R).appTop a = 1 := by
  let side₀ : L ⟶ L ⨿ R := coprod.inl
  let side₁ : R ⟶ L ⨿ R := coprod.inr
  let B : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ × ULift.{u} ℤ)
  let r₀ : B ⟶ Γ(L, side₀ ⁻¹ᵁ ⊤) :=
    CommRingCat.ofHom ((Int.castRingHom _).comp (ULift.ringEquiv.toRingHom.comp (RingHom.fst _ _)))
  let r₁ : B ⟶ Γ(R, side₁ ⁻¹ᵁ ⊤) :=
    CommRingCat.ofHom ((Int.castRingHom _).comp (ULift.ringEquiv.toRingHom.comp (RingHom.snd _ _)))
  let i := Scheme.coprodPresheafObjIso (⊤ : (L ⨿ R).Opens)
  let m := prod.lift r₀ r₁ ≫ i.inv
  have H₀ : m ≫ side₀.appTop = r₀ := by
    change (prod.lift r₀ r₁ ≫ i.inv) ≫ side₀.app ⊤ = r₀
    rw [← Scheme.coprodPresheafObjIso_hom_fst]
    change (prod.lift r₀ r₁ ≫ i.inv) ≫ (i.hom ≫ prod.fst) = r₀
    rw [Category.assoc, ← Category.assoc i.inv i.hom, i.inv_hom_id,
      Category.id_comp, prod.lift_fst]
  have H₁ : m ≫ side₁.appTop = r₁ := by
    change (prod.lift r₀ r₁ ≫ i.inv) ≫ side₁.app ⊤ = r₁
    rw [← Scheme.coprodPresheafObjIso_hom_snd]
    change (prod.lift r₀ r₁ ≫ i.inv) ≫ (i.hom ≫ prod.snd) = r₁
    rw [Category.assoc, ← Category.assoc i.inv i.hom, i.inv_hom_id,
      Category.id_comp, prod.lift_snd]
  refine ⟨m (0, 1), ?_, ?_⟩
  · have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H₀) (0, 1)
    change side₀.appTop (m (0,1)) = (Int.castRingHom ↑Γ(L, ⊤)) 0 at hh
    exact hh.trans (map_zero _)
  · have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H₁) (0, 1)
    change side₁.appTop (m (0,1)) = (Int.castRingHom ↑Γ(R, ⊤)) 1 at hh
    exact hh.trans (map_one _)

section Extension

variable {Y : Scheme.{u}} (g : Y ⟶ S)

abbrev Y₀ := pullback g leftChart

abbrev g₀ : Y₀ g ⟶ A := pullback.snd g leftChart

variable (W : A.Opens)

abbrev T := (g₀ g ⁻¹ᵁ W).toScheme

abbrev j : T g W ⟶ Y₀ g := (g₀ g ⁻¹ᵁ W).ι

def q : T g W ⟶ W.toScheme := IsOpenImmersion.lift W.ι (j g W ≫ g₀ g) (by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨g₀ g (j g W x), x.2⟩, rfl⟩)

theorem q_fac : q g W ≫ W.ι = j g W ≫ g₀ g :=
  IsOpenImmersion.lift_fac _ _ _

variable (l : W.toScheme ⟶ U.toScheme)

def toQ (hl : l ≫ U.ι = W.ι ≫ leftChart) : T g W ⟶ pullback g U.ι :=
  pullback.lift (j g W ≫ pullback.fst g leftChart) (q g W ≫ l) (by
    calc
      (j g W ≫ pullback.fst g leftChart) ≫ g =
          j g W ≫ (g₀ g ≫ leftChart) := by
        rw [Category.assoc, pullback.condition]
      _ = (j g W ≫ g₀ g) ≫ leftChart := (Category.assoc _ _ _).symm
      _ = (q g W ≫ W.ι) ≫ leftChart := by rw [q_fac]
      _ = (q g W ≫ l) ≫ U.ι := by simp only [Category.assoc, hl])

def d (hl : l ≫ U.ι = W.ι ≫ leftChart)
    (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f) : T g W ⟶ X :=
  toQ g W l hl ≫ iso.hom.left

variable (hl : l ≫ U.ι = W.ι ≫ leftChart)
variable (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f)

theorem d_fac : d g W l hl iso ≫ f = q g W ≫ l := by
  rw [d, Category.assoc]
  change toQ g W l hl ≫ (iso.hom.left ≫ (Over.mk f).hom) = _
  rw [Over.w]
  exact pullback.lift_snd _ _ _

instance : Mono (d g W l hl iso) := by
  haveI : Mono (toQ g W l hl) := by
    apply mono_of_mono_fac (pullback.lift_fst (j g W ≫ pullback.fst g leftChart)
      (q g W ≫ l) _)
  haveI : IsIso iso.hom.left := inferInstanceAs (IsIso ((Over.forget U.toScheme).map iso.hom))
  unfold d
  infer_instance

variable {g W l}

def back₀ (hl : l ≫ U.ι = W.ι ≫ leftChart)
    (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f)
    (v : W.toScheme ⟶ X) (hv : v ≫ f = l) : W.toScheme ⟶ Y₀ g :=
  pullback.lift (v ≫ iso.inv.left ≫ pullback.fst g U.ι) W.ι (by
    have h : iso.inv.left ≫ pullback.snd g U.ι = f := Over.w iso.inv
    calc
      (v ≫ iso.inv.left ≫ pullback.fst g U.ι) ≫ g =
          v ≫ iso.inv.left ≫ (pullback.snd g U.ι ≫ U.ι) := by
        simp only [Category.assoc, pullback.condition]
      _ = (v ≫ f) ≫ U.ι := by
        rw [← Category.assoc iso.inv.left (pullback.snd g U.ι) U.ι, h, Category.assoc]
      _ = W.ι ≫ leftChart := by rw [hv, hl])

def back (hl : l ≫ U.ι = W.ι ≫ leftChart)
    (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f)
    (v : W.toScheme ⟶ X) (hv : v ≫ f = l) : W.toScheme ⟶ T g W :=
  IsOpenImmersion.lift (j g W) (back₀ hl iso v hv) (by
    rintro _ ⟨x,rfl⟩
    have he : g₀ g (back₀ hl iso v hv x) = W.ι x := by
      rw [← Scheme.Hom.comp_apply]
      exact congrFun (congrArg (fun m : W.toScheme ⟶ A => (m : W.toScheme → A))
        (pullback.lift_snd _ _ _)) x
    have hm : back₀ hl iso v hv x ∈ (g₀ g ⁻¹ᵁ W) := by
      change g₀ g (back₀ hl iso v hv x) ∈ W
      rw [he]
      exact x.2
    exact ⟨⟨_, hm⟩, rfl⟩)

variable (v : W.toScheme ⟶ X) (hv : v ≫ f = l)

theorem back_fac : back hl iso v hv ≫ j g W = back₀ hl iso v hv :=
  IsOpenImmersion.lift_fac _ _ _

theorem back_q : back hl iso v hv ≫ q g W = 𝟙 _ := by
  apply (cancel_mono W.ι).mp
  rw [Category.assoc, q_fac, ← Category.assoc, back_fac, Category.id_comp]
  exact pullback.lift_snd _ _ _

theorem back_d : back hl iso v hv ≫ d g W l hl iso = v := by
  have he : back hl iso v hv ≫ toQ g W l hl = v ≫ iso.inv.left := by
    apply pullback.hom_ext
    · have h : toQ g W l hl ≫ pullback.fst g U.ι = j g W ≫ pullback.fst g leftChart :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, h, ← Category.assoc (back hl iso v hv), back_fac,
        back₀, pullback.lift_fst, Category.assoc]
    · have h : toQ g W l hl ≫ pullback.snd g U.ι = q g W ≫ l := pullback.lift_snd _ _ _
      have h' : iso.inv.left ≫ pullback.snd g U.ι = f := Over.w iso.inv
      rw [Category.assoc, h, ← Category.assoc (back hl iso v hv), back_q,
        Category.id_comp, Category.assoc, h', hv]
  rw [d, ← Category.assoc, he, Category.assoc]
  change v ≫ (iso.inv ≫ iso.hom).left = v
  rw [iso.inv_hom_id]
  exact Category.comp_id _

end Extension

theorem app_comp_apply {D E F : Scheme.{u}} (a : D ⟶ E) (b : E ⟶ F)
    (x : Γ(F, ⊤)) : (a ≫ b).appTop x = a.appTop (b.appTop x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop a b)) x

theorem app_id_apply {D : Scheme.{u}} (x : Γ(D, ⊤)) : Scheme.Hom.appTop (𝟙 D) x = x := by
  rw [Scheme.Hom.id_appTop]
  rfl

theorem away_iso {Y : Scheme.{u}} (g : Y ⟶ S)
    (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f) : IsIso (q g P) := by
  let l := inAway.{u}
  have hl : l ≫ U.ι = P.ι ≫ leftChart := inAway_fac
  let v : P.toScheme ⟶ X := l ≫ side₀
  have hv : v ≫ f = l := by
    change (l ≫ side₀) ≫ f = l
    rw [Category.assoc, left_desc, Category.comp_id]
  let b := back hl iso v hv
  have hb : b ≫ q g P = 𝟙 _ := back_q hl iso v hv
  have hdf := d_fac g P l hl iso
  have hRange : Set.range ⇑(d g P l hl iso) ⊆ Set.range ⇑side₀ := by
    rintro _ ⟨x, rfl⟩
    rcases side_cover (d g P l hl iso x) with h | ⟨y, hy⟩
    · exact h
    · exfalso
      have hh := congrArg f hy
      change (side₁ ≫ f) y = (d g P l hl iso ≫ f) x at hh
      rw [hdf] at hh
      rw [right_desc] at hh
      exact (Set.disjoint_left.mp inUnion_disjoint) ⟨y,hh⟩ ⟨q g P x,rfl⟩
  let m := IsOpenImmersion.lift side₀ (d g P l hl iso) hRange
  have hm : m ≫ side₀ = d g P l hl iso := IsOpenImmersion.lift_fac _ _ _
  have hm' : m = q g P ≫ l := by
    rw [← hdf, ← hm, Category.assoc, left_desc, Category.comp_id]
  refine ⟨⟨b, ?_, hb⟩⟩
  apply (cancel_mono (d g P l hl iso)).mp
  rw [Category.assoc, show b ≫ d g P l hl iso = v from back_d hl iso v hv,
    Category.id_comp, ← hm, hm', Category.assoc]

theorem loc_appTop {Z : Scheme.{u}} [IsAffine Z] (r : Γ(Z, ⊤))
    (W : Z.Opens) (h : W = Z.basicOpen r) :
    letI : Algebra Γ(Z, ⊤) Γ(W.toScheme, ⊤) := W.ι.appTop.hom.toAlgebra
    IsLocalization.Away r Γ(W.toScheme, ⊤) := by
  have hv : W.ι ''ᵁ (⊤ : W.toScheme.Opens) = Z.basicOpen r := by
    rw [← h]
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  rw [Scheme.Opens.ι_appTop]
  exact (isAffineOpen_top Z).isLocalization_of_eq_basicOpen r (homOfLE le_top) hv

def topSect (r : R.{u}) : Γ(A, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r

theorem topSect_hom (r : R.{u}) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom (topSect r) = r := by
  let B : CommRingCat.{u} := CommRingCat.of R
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso B).inv_hom_id) r

theorem basic_eq (r : R.{u}) : basic r = A.basicOpen (topSect r) := by
  rw [← Scheme.toSpecΓ_preimage_basicOpen, ← SpecMap_ΓSpecIso_hom,
    SpecMap_preimage_basicOpen]
  exact congrArg basic (topSect_hom r).symm

theorem topSect_idem (n : ℕ) :
    topSect (e.{u} n) * topSect (e n) = topSect (e n) := by
  unfold topSect
  rw [← map_mul, e_mul_e]

theorem q_agrees {Y : Scheme.{u}} (g : Y ⟶ S) (W : A.Opens) (r : Γ(A, ⊤)) :
    (q g W).appTop (W.ι.appTop r) = (j g W).appTop ((g₀ g).appTop r) := by
  rw [← app_comp_apply, ← app_comp_apply, q_fac]

theorem coord_power_ne_zero (n : ℕ) :
    ((basic (e.{u} n)).ι.appTop (topSect p)) ^ n ≠ 0 := by
  let W := basic (e.{u} n)
  letI : Algebra Γ(A, ⊤) Γ(W.toScheme, ⊤) := W.ι.appTop.hom.toAlgebra
  haveI : IsLocalization.Away (topSect (e n)) Γ(W.toScheme, ⊤) :=
    loc_appTop _ _ (basic_eq _)
  intro h
  have heq : algebraMap Γ(A, ⊤) Γ(W.toScheme, ⊤) (topSect p ^ n) =
      algebraMap Γ(A, ⊤) Γ(W.toScheme, ⊤) 0 := by
    rw [map_pow, map_zero]
    exact h
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (topSect (e n)) heq
  rw [mul_zero] at hk
  let rh := (Scheme.ΓSpecIso (CommRingCat.of R.{u})).hom
  have hh : (e.{u} n) ^ k * p.{u} ^ n = 0 := calc
    _ = rh (topSect (e n) ^ k * topSect p ^ n) := by
      rw [map_mul, map_pow, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ k) (topSect_hom (e n)).symm)
        (congrArg (· ^ n) (topSect_hom p).symm)
    _ = rh 0 := congrArg (fun r : Γ(A, ⊤) => rh r) hk
    _ = 0 := map_zero _
  have hhn := congrFun hh n
  change e n n ^ k * p n ^ n = 0 at hhn
  exact p_pow_ne_zero n (by simpa [e] using hhn)

set_option maxHeartbeats 800000 in
theorem no_extension {Y : Scheme.{u}} (g : Y ⟶ S) [IsFinite g]
    (iso : Over.mk (pullback.snd g U.ι) ≅ Over.mk f) : False := by
  letI : IsFinite (g₀ g) := by dsimp [g₀]; infer_instance
  letI : IsAffine (Y₀ g) := isAffine_of_isAffineHom (g₀ g)
  letI : Algebra Γ(A, ⊤) Γ(Y₀ g, ⊤) := (g₀ g).appTop.hom.toAlgebra
  have hf : (g₀ g).appTop.hom.Finite :=
    IsFinite.finite_app (g₀ g) ⊤ (isAffineOpen_top A)
  letI : Module.Finite Γ(A, ⊤) Γ(Y₀ g, ⊤) := hf
  let z : Γ(A, ⊤) := topSect p
  have hPow (a : Γ(Y₀ g, ⊤)) :
      ∃ k : ℕ, ∃ r : Γ(A, ⊤), z ^ k • a = algebraMap Γ(A, ⊤) Γ(Y₀ g, ⊤) r := by
    letI : Algebra Γ(A, ⊤) Γ(P.toScheme, ⊤) := P.ι.appTop.hom.toAlgebra
    letI : Algebra Γ(Y₀ g, ⊤) Γ(T g P, ⊤) := (j g P).appTop.hom.toAlgebra
    haveI : IsLocalization.Away z Γ(P.toScheme, ⊤) := loc_appTop _ _ (basic_eq _)
    have hW : (g₀ g ⁻¹ᵁ P) = (Y₀ g).basicOpen ((g₀ g).appTop z) := by
      rw [show P = A.basicOpen z from basic_eq _, Scheme.preimage_basicOpen]
      rfl
    haveI : IsLocalization.Away (algebraMap Γ(A, ⊤) Γ(Y₀ g, ⊤) z) Γ(T g P, ⊤) :=
      loc_appTop _ _ hW
    haveI : IsIso (q g P) := away_iso g iso
    have hs : Function.Surjective (q g P).appTop.hom := by
      intro c
      refine ⟨(inv (q g P)).appTop c, ?_⟩
      change (q g P).appTop ((inv (q g P)).appTop c) = c
      rw [← app_comp_apply, IsIso.hom_inv_id, app_id_apply]
    exact power_lift z (q g P).appTop.hom hs (q_agrees g P) a
  obtain ⟨n, hn⟩ := uniform_power z hPow
  let W := basic (e.{u} n)
  let l : W.toScheme ⟶ U.toScheme := W.ι ≫ inRight
  have hl : l ≫ U.ι = W.ι ≫ leftChart := by
    change (W.ι ≫ inRight) ≫ U.ι = W.ι ≫ leftChart
    rw [Category.assoc, inRight_fac, coord_agree (V := W) (le_iSup (fun i => basic (e i)) n)]
  let v₀ : W.toScheme ⟶ X := l ≫ side₀
  let v₁ : W.toScheme ⟶ X := W.ι ≫ side₁
  have hv₀ : v₀ ≫ f = l := by
    change (l ≫ side₀) ≫ f = l
    rw [Category.assoc, left_desc, Category.comp_id]
  have hv₁ : v₁ ≫ f = l := by
    change (W.ι ≫ side₁) ≫ f = W.ι ≫ inRight
    rw [Category.assoc, right_desc]
  let d' := d g W l hl iso
  let w₀ := back hl iso v₀ hv₀
  let w₁ := back hl iso v₁ hv₁
  obtain ⟨c, hc₀, hc₁⟩ := separate_sides U.{u}.toScheme A
  letI : Algebra Γ(Y₀ g, ⊤) Γ(T g W, ⊤) := (j g W).appTop.hom.toAlgebra
  let E : Γ(Y₀ g, ⊤) := (g₀ g).appTop (topSect (e n))
  have hW : (g₀ g ⁻¹ᵁ W) = (Y₀ g).basicOpen E := by
    rw [show W = A.basicOpen (topSect (e n)) from basic_eq _, Scheme.preimage_basicOpen]
    rfl
  haveI : IsLocalization.Away E Γ(T g W, ⊤) := loc_appTop _ _ hW
  have hE : E * E = E := by
    change (g₀ g).appTop (topSect (e n)) * (g₀ g).appTop (topSect (e n)) =
      (g₀ g).appTop (topSect (e n))
    rw [← map_mul, topSect_idem]
  obtain ⟨a, ha⟩ := idempotent_localization_surjective hE (d'.appTop c)
  change (j g W).appTop a = d'.appTop c at ha
  have hw₀ : (w₀ ≫ j g W).appTop a = 0 := by
    rw [app_comp_apply, ha, ← app_comp_apply, show w₀ ≫ d' = v₀ from back_d hl iso v₀ hv₀,
      show v₀ = l ≫ side₀ from rfl, app_comp_apply, hc₀, map_zero]
  have hw₁ : (w₁ ≫ j g W).appTop a = 1 := by
    rw [app_comp_apply, ha, ← app_comp_apply, show w₁ ≫ d' = v₁ from back_d hl iso v₁ hv₁,
      show v₁ = W.ι ≫ side₁ from rfl, app_comp_apply, hc₁, map_one]
  have hwbase (v : W.toScheme ⟶ X) (hv : v ≫ f = l) :
      (back hl iso v hv ≫ j g W) ≫ g₀ g = W.ι := by
    rw [Category.assoc, ← q_fac, ← Category.assoc, back_q, Category.id_comp]
  obtain ⟨r, hr⟩ := hn a
  rw [Algebra.smul_def, map_pow] at hr
  change (g₀ g).appTop z ^ n * a = (g₀ g).appTop r at hr
  have h₀ := congrArg (fun a : Γ(Y₀ g, ⊤) => (w₀ ≫ j g W).appTop a) hr
  have h₁ := congrArg (fun a : Γ(Y₀ g, ⊤) => (w₁ ≫ j g W).appTop a) hr
  simp only [map_mul, map_pow, hw₀, ← app_comp_apply, mul_zero] at h₀
  simp only [map_mul, map_pow, hw₁, ← app_comp_apply, mul_one] at h₁
  have hb₀ : (w₀ ≫ j g W) ≫ g₀ g = W.ι := hwbase v₀ hv₀
  have hb₁ : (w₁ ≫ j g W) ≫ g₀ g = W.ι := hwbase v₁ hv₁
  rw [hb₀] at h₀
  rw [hb₁] at h₁
  exact coord_power_ne_zero.{u} n (h₁.trans h₀.symm)

end

end Mo178185

theorem OMA.disproof : ¬ (@OMA.S_mo_178185.claim) := by
  intro h
  obtain ⟨Y, g, hg, ⟨iso⟩⟩ :=
    h Mo178185.S Mo178185.U Mo178185.U_compact Mo178185.U_dense
      Mo178185.X Mo178185.f Mo178185.finite_f Mo178185.surj_f
  exact Mo178185.no_extension g iso
