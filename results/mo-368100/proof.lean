-- sprint: S132
-- model: gpt-6.2-sol
-- The regular monomial lemmas build on earlier factory Lean work for this problem.
import OMAStatements.S_mo_368100



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
theorem mo368100_monoidAway (R M N : Type u) [CommRing R] [CommMonoid M] [CommMonoid N]
    (m : M) (F : M →* N) (hf : Function.Injective F) (hu : IsUnit (F m))
    (hdiv : ∀ b : N, ∃ (n : ℕ) (a : M), b * F m ^ n = F a) :
    letI : Algebra (MonoidAlgebra R M) (MonoidAlgebra R N) :=
      (MonoidAlgebra.mapDomainRingHom R F).toAlgebra
    IsLocalization.Away (MonoidAlgebra.of R M m) (MonoidAlgebra R N) := by
  letI : Algebra (MonoidAlgebra R M) (MonoidAlgebra R N) :=
    (MonoidAlgebra.mapDomainRingHom R F).toAlgebra
  let ρ := MonoidAlgebra.mapDomainAlgHom R R F
  let u := MonoidAlgebra.of R M m
  let v := ρ u
  have hmap (x : M) : ρ (MonoidAlgebra.of R M x) = MonoidAlgebra.of R N (F x) := by
    simp [ρ, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of]
  refine IsLocalization.Away.mk u ?_ ?_ ?_
  · change IsUnit v
    simpa only [v, u, hmap] using hu.map (MonoidAlgebra.of R N)
  · change ∀ b : MonoidAlgebra R N, ∃ n a, b * v ^ n = ρ a
    intro b
    refine MonoidAlgebra.induction_on
      (motive := fun c => ∃ (n : ℕ) (a : MonoidAlgebra R M), c * v ^ n = ρ a) b ?_ ?_ ?_
    · intro x
      obtain ⟨n, a, hn⟩ := hdiv x
      refine ⟨n, MonoidAlgebra.of R M a, ?_⟩
      simpa only [v, u, hmap, map_pow, map_mul] using congrArg (MonoidAlgebra.of R N) hn
    · intro x y hx hy
      obtain ⟨i, a, hi⟩ := hx
      obtain ⟨j, b, hj⟩ := hy
      refine ⟨i + j, a * u ^ j + b * u ^ i, ?_⟩
      calc
        (x + y) * v ^ (i + j) = (x * v ^ i) * v ^ j + (y * v ^ j) * v ^ i := by
          rw [pow_add]
          ring
        _ = ρ (a * u ^ j + b * u ^ i) := by simp only [hi, hj, map_add, map_mul, map_pow, v]
    · intro r x hx
      obtain ⟨n, a, ha⟩ := hx
      refine ⟨n, r • a, ?_⟩
      rw [smul_mul_assoc, ha, map_smul]
  · intro a b hab
    have hr : Function.Injective ρ := MonoidAlgebra.mapDomain_injective hf
    have hab' : ρ a = ρ b := hab
    exact ⟨0, by rw [hr hab']⟩

theorem mo368100_monoidAway_spec (R M N : Type u) [CommRing R] [CommMonoid M] [CommMonoid N]
    (m : M) (F : M →* N) (hf : Function.Injective F) (hu : IsUnit (F m))
    (hdiv : ∀ b : N, ∃ (n : ℕ) (a : M), b * F m ^ n = F a) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R F))) ∧
      Set.range (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R F))) =
        (PrimeSpectrum.basicOpen (MonoidAlgebra.of R M m) : Set (PrimeSpectrum (MonoidAlgebra R M))) := by
  letI := (MonoidAlgebra.mapDomainRingHom R F).toAlgebra
  have := mo368100_monoidAway R M N m F hf hu hdiv
  exact ⟨IsOpenImmersion.of_isLocalization (MonoidAlgebra.of R M m),
    PrimeSpectrum.localization_away_comap_range _ _⟩

def mo368100_regularMonoid {A K G : Type u} [CommRing A] [CommRing K] [Group G]
    (j : A →+* K) (ev : G →* Kˣ) : Submonoid G where
  carrier := {m | (ev m : K) ∈ j.range}
  one_mem' := by
    change (ev 1 : K) ∈ j.range
    rw [map_one, Units.val_one]
    exact j.range.one_mem
  mul_mem' {m n} hm hn := by
    change (ev (m * n) : K) ∈ j.range
    rw [map_mul, Units.val_mul]
    exact j.range.mul_mem hm hn

theorem mo368100_regularMonoid_mono {A B K G : Type u}
    [CommRing A] [CommRing B] [CommRing K] [Group G]
    (f : A →+* B) (j : B →+* K) (ev : G →* Kˣ) :
    mo368100_regularMonoid (j.comp f) ev ≤ mo368100_regularMonoid j ev := by
  intro m hm
  obtain ⟨a, ha⟩ := (show (ev m : K) ∈ (j.comp f).range from hm)
  exact ⟨f a, ha⟩

theorem mo368100_regularMonoid_overlap {A B K G : Type u}
    [CommRing A] [CommRing B] [CommRing K] [Group G] [Algebra A B]
    (f : A) [IsLocalization.Away f B] (j : B →+* K) (ev : G →* Kˣ)
    (m : mo368100_regularMonoid (j.comp (algebraMap A B)) ev)
    (hm : (ev m : K) = j (algebraMap A B f)) :
    let q := Submonoid.inclusion (mo368100_regularMonoid_mono (algebraMap A B) j ev)
    IsUnit (q m) ∧ ∀ b, ∃ (n : ℕ) (a : mo368100_regularMonoid (j.comp (algebraMap A B)) ev), b * q m ^ n = q a := by
  let q := Submonoid.inclusion (mo368100_regularMonoid_mono (algebraMap A B) j ev)
  constructor
  · have hunit := IsLocalization.map_units B (⟨f, ⟨1, pow_one f⟩⟩ : Submonoid.powers f)
    obtain ⟨w, hw⟩ := hunit
    have heq : Units.map j.toMonoidHom w = ev m := by
      apply Units.ext
      change j w = (ev m : K)
      rw [hw, hm]
    have hinv : j ((w⁻¹ : Bˣ) : B) = (ev (m : G)⁻¹ : K) := by
      change ((Units.map j.toMonoidHom (w⁻¹)) : K) = _
      rw [map_inv, heq, map_inv]
    let m' : mo368100_regularMonoid j ev := ⟨(m : G)⁻¹, ⟨↑(w⁻¹), hinv⟩⟩
    exact ⟨⟨q m, m', Subtype.ext (mul_inv_cancel _), Subtype.ext (inv_mul_cancel _)⟩, rfl⟩
  · intro b
    obtain ⟨x, hx⟩ := (show (ev b : K) ∈ j.range from b.2)
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f x
    have he : j (algebraMap A B a) = (ev ((b : G) * (m : G) ^ n) : K) := by
      rw [← ha, map_mul, map_pow, hx, ← hm]
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    exact ⟨n, ⟨(b : G) * (m : G) ^ n, ⟨a, he⟩⟩, Subtype.ext rfl⟩

theorem mo368100_regularMonoid_eval {A K G : Type u} [CommRing A] [CommRing K] [Group G]
    (j : A →+* K) (hj : Function.Injective j) (ev : G →* Kˣ) :
    ∃ b : mo368100_regularMonoid j ev →* A, ∀ m, j (b m) = (ev m : K) := by
  classical
  have hex (m : mo368100_regularMonoid j ev) : ∃ a : A, j a = (ev m : K) := m.2
  choose b hb using hex
  refine ⟨{ toFun := b, map_one' := ?_, map_mul' := ?_ }, hb⟩
  · apply hj
    change j (b 1) = j 1
    rw [hb, map_one]
    change (ev 1 : K) = 1
    simp
  · intro a c
    apply hj
    change j (b (a * c)) = j (b a * b c)
    rw [hb, map_mul, hb, hb]
    change (ev ((a : G) * (c : G)) : K) = _
    simp


theorem mo368100_regularMonoid_overlap_spec {R A B K G : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommGroup G] [Algebra A B]
    (f : A) [IsLocalization.Away f B] (j : B →+* K) (ev : G →* Kˣ)
    (m : mo368100_regularMonoid (j.comp (algebraMap A B)) ev)
    (hm : (ev m : K) = j (algebraMap A B f)) :
    let M := mo368100_regularMonoid (j.comp (algebraMap A B)) ev
    let N := mo368100_regularMonoid j ev
    let q := Submonoid.inclusion (mo368100_regularMonoid_mono (algebraMap A B) j ev)
    let i := Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R q))
    IsOpenImmersion i ∧ Set.range i =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.of R M m) : Set (PrimeSpectrum (MonoidAlgebra R M))) := by
  let M := mo368100_regularMonoid (j.comp (algebraMap A B)) ev
  let N := mo368100_regularMonoid j ev
  let q : M →* N := Submonoid.inclusion (mo368100_regularMonoid_mono (algebraMap A B) j ev)
  obtain ⟨hu, hd⟩ := mo368100_regularMonoid_overlap f j ev m hm
  have hq : Function.Injective q := Submonoid.inclusion_injective _
  exact mo368100_monoidAway_spec R M N m q hq hu hd

theorem mo368100_inter_basic_from_left {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (a : Γ(X, U)) (b : Γ(X, V))
    (h : X.basicOpen a ≤ V) :
    ∃ (n : ℕ) (c : Γ(X, U)),
      X.basicOpen c = X.basicOpen a ⊓ X.basicOpen b ∧
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom c =
        (X.presheaf.map (homOfLE h).op).hom b *
          ((X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom a) ^ (n + 1) := by
  let W := X.basicOpen a
  let r : Γ(X, U) ⟶ Γ(X, W) := X.presheaf.map (homOfLE (X.basicOpen_le a)).op
  let b' : Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom b
  letI : Algebra Γ(X, U) Γ(X, W) := r.hom.toAlgebra
  have hloc : IsLocalization.Away a Γ(X, W) := hU.isLocalization_basicOpen a
  obtain ⟨n, d, hd⟩ := IsLocalization.Away.surj a b'
  change b' * (r.hom a) ^ n = r.hom d at hd
  have hb' : X.basicOpen b' = W ⊓ X.basicOpen b := by
    exact X.basicOpen_res _ _
  have hunit : IsUnit (r.hom a) :=
    IsLocalization.map_units Γ(X, W) (⟨a, ⟨1, pow_one a⟩⟩ : Submonoid.powers a)
  have he := congrArg (fun z : Γ(X, W) => X.basicOpen z) hd
  change X.basicOpen (b' * r.hom a ^ n) = X.basicOpen (r.hom d) at he
  rw [X.basicOpen_mul, X.basicOpen_of_isUnit (hunit.pow _), hb',
    inf_eq_left.mpr inf_le_left] at he
  change W ⊓ X.basicOpen b =
    X.basicOpen ((X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom d) at he
  rw [X.basicOpen_res] at he
  refine ⟨n, a * d, ?_, ?_⟩
  · rw [X.basicOpen_mul]
    exact he.symm
  · change r.hom (a * d) = b' * r.hom a ^ (n + 1)
    rw [map_mul, ← hd, pow_succ]
    ac_rfl


namespace Sprint132
noncomputable section
open TopologicalSpace Opposite
variable {X : Scheme.{u}} [IsIntegral X]

structure Chart (X : Scheme.{u}) where
  opens : X.Opens
  affine : IsAffineOpen opens
  inhabited : Nonempty opens

instance (U : Chart X) : Nonempty U.opens := U.inhabited

variable {G : Type u} [CommGroup G] (ev : G →* X.functionFieldˣ)

abbrev regular (U : Chart X) := mo368100_regularMonoid (X.germToFunctionField U.opens).hom ev

noncomputable def evaluate (U : Chart X) : regular ev U →* Γ(X, U.opens) :=
  (mo368100_regularMonoid_eval _ (X.germToFunctionField_injective U.opens) ev).choose

theorem evaluate_germ (U : Chart X) (m : regular ev U) :
    (X.germToFunctionField U.opens).hom (evaluate ev U m) = (ev m : X.functionField) :=
  (mo368100_regularMonoid_eval _ (X.germToFunctionField_injective U.opens) ev).choose_spec m

def basic (U V : Chart X) : Prop :=
  ∃ m : regular ev V, X.basicOpen (evaluate ev V m) = U.opens

theorem basic_le {U V : Chart X} (h : basic ev U V) : U.opens ≤ V.opens := by
  obtain ⟨m, hm⟩ := h
  rw [← hm]
  exact X.basicOpen_le _

theorem basic_refl (U : Chart X) : basic ev U U := by
  exact ⟨1, by rw [map_one, X.basicOpen_of_isUnit isUnit_one]⟩

theorem germ_res_opens {U V : X.Opens} [Nonempty U] [Nonempty V] (h : U ≤ V) :
    (X.germToFunctionField U).hom.comp
        (X.presheaf.map (homOfLE h).op).hom =
      (X.germToFunctionField V).hom := by
  apply RingHom.ext
  intro a
  exact X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) _ a

theorem germ_res {U V : Chart X} (h : U.opens ≤ V.opens) :
    (X.germToFunctionField U.opens).hom.comp
        (X.presheaf.map (homOfLE h).op).hom =
      (X.germToFunctionField V.opens).hom :=
  germ_res_opens h

def restrictM {U V : Chart X} (h : U.opens ≤ V.opens) : regular ev V →* regular ev U :=
  Submonoid.inclusion (by
    change mo368100_regularMonoid (X.germToFunctionField V.opens).hom ev ≤ _
    rw [← germ_res h]
    exact mo368100_regularMonoid_mono _ _ ev)

theorem evaluate_restrict {U V : Chart X} (h : U.opens ≤ V.opens) (m : regular ev V) :
    evaluate ev U (restrictM ev h m) =
      (X.presheaf.map (homOfLE h).op).hom (evaluate ev V m) := by
  apply X.germToFunctionField_injective U.opens
  rw [evaluate_germ, ← RingHom.comp_apply, germ_res, evaluate_germ]
  rfl

theorem basic_trans {U V W : Chart X} (hUV : basic ev U V) (hVW : basic ev V W) :
    basic ev U W := by
  obtain ⟨a, ha⟩ := hVW
  obtain ⟨b, hb⟩ := hUV
  have hle : X.basicOpen (evaluate ev W a) ≤ V.opens := ha.le
  obtain ⟨n, c, hc, hres⟩ :=
    mo368100_inter_basic_from_left W.affine (evaluate ev W a) (evaluate ev V b) hle
  have hW : X.basicOpen (evaluate ev W a) ≤ W.opens := X.basicOpen_le _
  letI : Nonempty (X.basicOpen (evaluate ev W a)) := ha.symm ▸ V.inhabited
  have he : (X.germToFunctionField W.opens).hom c =
      (ev ((b : G) * (a : G) ^ (n + 1)) : X.functionField) := by
    have hh := congrArg (X.germToFunctionField (X.basicOpen (evaluate ev W a))).hom hres
    rw [map_mul, map_pow, ← RingHom.comp_apply, germ_res_opens,
      ← RingHom.comp_apply, germ_res_opens, ← RingHom.comp_apply, germ_res_opens,
      evaluate_germ, evaluate_germ] at hh
    simpa only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] using hh
  let m : regular ev W := ⟨(b : G) * (a : G) ^ (n + 1), c, he⟩
  have hm : evaluate ev W m = c :=
    X.germToFunctionField_injective W.opens ((evaluate_germ ev W m).trans he.symm)
  refine ⟨m, ?_⟩
  rw [hm, hc, ha, hb, inf_eq_right.mpr (basic_le ev ⟨b, hb⟩)]


structure DChart (X : Scheme.{u}) [IsIntegral X] {G : Type u} [CommGroup G]
    (_ : G →* X.functionFieldˣ) extends Chart X

instance : CoeOut (DChart X ev) (Chart X) := ⟨DChart.toChart⟩

instance (U : DChart X ev) : Nonempty U.opens := U.inhabited

instance : Preorder (DChart X ev) where
  le U V := basic ev (U : Chart X) (V : Chart X)
  le_refl U := basic_refl ev U
  le_trans U V W := basic_trans ev

abbrev ambient (R : CommRingCat.{u}) (U : Chart X) :=
  Spec (.of (MonoidAlgebra R (regular ev U)))

def ambientMap (R : CommRingCat.{u}) {U V : Chart X} (h : U.opens ≤ V.opens) :
    ambient ev R U ⟶ ambient ev R V :=
  Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R (restrictM ev h)))

@[simp] theorem ambientMap_id (R : CommRingCat.{u}) (U : Chart X) :
    ambientMap ev R (U := U) (V := U) le_rfl = 𝟙 _ := by
  have he : restrictM ev (U := U) (V := U) le_rfl = MonoidHom.id _ :=
    MonoidHom.ext fun _ => Subtype.ext rfl
  simp [ambientMap, he]

theorem ambientMap_comp (R : CommRingCat.{u}) {U V W : Chart X}
    (h : U.opens ≤ V.opens) (k : V.opens ≤ W.opens) :
    ambientMap ev R h ≫ ambientMap ev R k = ambientMap ev R (h.trans k) := by
  have he : (restrictM ev h).comp (restrictM ev k) = restrictM ev (h.trans k) :=
    MonoidHom.ext fun _ => Subtype.ext rfl
  unfold ambientMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp, he]

private theorem linkedOverlap {R A B K G : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommGroup G]
    [Algebra A B] (f : A) [IsLocalization.Away f B]
    (j : A →+* K) (k : B →+* K) (hkj : k.comp (algebraMap A B) = j) (ev : G →* Kˣ)
    (m : mo368100_regularMonoid j ev) (hm : (ev m : K) = j f) :
    let q := Submonoid.inclusion (show mo368100_regularMonoid j ev ≤
        mo368100_regularMonoid k ev by rw [← hkj]; exact mo368100_regularMonoid_mono _ _ _)
    let i := Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R q))
    IsOpenImmersion i ∧ Set.range i =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.of R _ m) : Set (PrimeSpectrum (MonoidAlgebra R _))) := by
  subst j
  exact mo368100_regularMonoid_overlap_spec f k ev m hm

theorem ambientRange (R : CommRingCat.{u}) {U V : Chart X} (m : regular ev V)
    (hm : X.basicOpen (evaluate ev V m) = U.opens) :
    IsOpenImmersion (ambientMap ev R (basic_le ev ⟨m, hm⟩)) ∧
    Set.range (ambientMap ev R (basic_le ev ⟨m, hm⟩)) =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.of R _ m) :
        Set (PrimeSpectrum (MonoidAlgebra R (regular ev V)))) := by
  cases U with
  | mk U hU hne =>
  dsimp only at hm
  subst U
  letI : Algebra Γ(X, V.opens) Γ(X, X.basicOpen (evaluate ev V m)) :=
    X.algebra_section_section_basicOpen _
  have : IsLocalization.Away (evaluate ev V m) Γ(X, X.basicOpen (evaluate ev V m)) :=
    V.affine.isLocalization_basicOpen _
  letI := hne
  exact linkedOverlap (R := R) (evaluate ev V m)
    (X.germToFunctionField V.opens).hom
    (X.germToFunctionField (X.basicOpen (evaluate ev V m))).hom
    (germ_res_opens (X.basicOpen_le _)) ev m (evaluate_germ ev V m).symm

def diagram (R : CommRingCat.{u}) : DChart X ev ⥤ Scheme.{u} where
  obj U := ambient ev R U
  map h := ambientMap ev R (basic_le ev (leOfHom h))
  map_id U := ambientMap_id ev R U
  map_comp f g := (ambientMap_comp ev R _ _).symm

theorem intersection {U V W : Chart X} {a b : regular ev W}
    (ha : X.basicOpen (evaluate ev W a) = U.opens)
    (hb : X.basicOpen (evaluate ev W b) = V.opens) :
    ∃ T : Chart X, basic ev T U ∧ basic ev T V ∧
      X.basicOpen (evaluate ev W (a * b)) = T.opens := by
  have hab : X.basicOpen (evaluate ev W (a * b)) = U.opens ⊓ V.opens := by
    rw [map_mul, X.basicOpen_mul, ha, hb]
  have hne : Nonempty (U.opens ⊓ V.opens : X.Opens) := by
    have hu := (genericPoint_spec X).mem_open_set_iff U.opens.isOpen |>.mpr
      (by simpa only [Set.univ_inter] using Set.nonempty_coe_sort.mp U.inhabited)
    have hv := (genericPoint_spec X).mem_open_set_iff V.opens.isOpen |>.mpr
      (by simpa only [Set.univ_inter] using Set.nonempty_coe_sort.mp V.inhabited)
    exact ⟨⟨genericPoint X, hu, hv⟩⟩
  let T : Chart X := ⟨U.opens ⊓ V.opens, hab ▸ W.affine.basicOpen _, hne⟩
  refine ⟨T, ⟨restrictM ev (basic_le ev ⟨a, ha⟩) b, ?_⟩,
    ⟨restrictM ev (basic_le ev ⟨b, hb⟩) a, ?_⟩, hab⟩
  · rw [evaluate_restrict, X.basicOpen_res, hb]
  · rw [evaluate_restrict, X.basicOpen_res, ha, inf_comm]

instance diagram_open (R : CommRingCat.{u}) {U V : DChart X ev} (f : U ⟶ V) :
    IsOpenImmersion ((diagram ev R).map f) := by
  obtain ⟨m, hm⟩ : basic ev U V := leOfHom f
  exact (ambientRange ev R m hm).1

instance diagram_locallyDirected (R : CommRingCat.{u}) :
    ((diagram ev R) ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro U V W f g x y hxy
    obtain ⟨a, ha⟩ : basic ev U W := leOfHom f
    obtain ⟨b, hb⟩ : basic ev V W := leOfHom g
    obtain ⟨T, hTU, hTV, hTW⟩ := intersection ev ha hb
    let l : DChart X ev := ⟨T⟩
    let i : l ⟶ U := homOfLE hTU
    let j : l ⟶ V := homOfLE hTV
    have hf : (diagram ev R).map f = ambientMap ev R (basic_le ev ⟨a, ha⟩) := rfl
    have hg : (diagram ev R).map g = ambientMap ev R (basic_le ev ⟨b, hb⟩) := rfl
    change (diagram ev R).map f x = (diagram ev R).map g y at hxy
    have hx : (diagram ev R).map f x ∈
        (PrimeSpectrum.basicOpen (MonoidAlgebra.of R _ a) : Set (PrimeSpectrum (MonoidAlgebra R (regular ev W)))) := by
      rw [← (ambientRange ev R a ha).2, ← hf]
      exact Set.mem_range_self x
    have hy : (diagram ev R).map f x ∈
        (PrimeSpectrum.basicOpen (MonoidAlgebra.of R _ b) : Set (PrimeSpectrum (MonoidAlgebra R (regular ev W)))) := by
      rw [hxy, ← (ambientRange ev R b hb).2, ← hg]
      exact Set.mem_range_self y
    obtain ⟨z, hz⟩ : (diagram ev R).map f x ∈
        Set.range (ambientMap ev R (basic_le ev ⟨a * b, hTW⟩)) := by
      rw [(ambientRange ev R (a * b) hTW).2, map_mul, PrimeSpectrum.basicOpen_mul]
      exact ⟨hx, hy⟩
    change (↑((diagram ev R).obj l)) at z
    have hfi : (diagram ev R).map (i ≫ f) z = (diagram ev R).map f x := hz
    have hgj : (diagram ev R).map (j ≫ g) z = (diagram ev R).map g y :=
      hz.trans hxy
    refine ⟨l, i, j, z, ?_, ?_⟩
    · change (diagram ev R).map i z = x
      apply ((diagram ev R).map f).isOpenEmbedding.injective
      simpa only [Functor.map_comp, Scheme.Hom.comp_apply] using hfi
    · change (diagram ev R).map j z = y
      apply ((diagram ev R).map g).isOpenEmbedding.injective
      simpa only [Functor.map_comp, Scheme.Hom.comp_apply] using hgj

end
end Sprint132


open scoped TensorProduct nonZeroDivisors
open TensorProduct Algebra
open CategoryTheory AlgebraicGeometry


section
variable {R S : Type u} [CommRing R] [IsDomain R] [rNormal : IsIntegrallyClosed R]
  [CommRing S] [Algebra R S] [Algebra.Smooth R S]

private theorem integral_of_generic_mem (y : S ⊗[R] FractionRing R)
    (hy : IsIntegral S y) :
    y ∈ (algebraMap S (S ⊗[R] FractionRing R)).range := by
  obtain ⟨z, hz⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
      (B := FractionRing R)).2 ⟨y, hy⟩
  have he := congrArg Subtype.val hz
  change ((toIntegralClosure R S (FractionRing R) z : integralClosure _ _ ) :
    S ⊗[R] FractionRing R) = y at he
  rw [← he]
  clear he hz
  change ((Algebra.TensorProduct.map (.id R S) (integralClosure R (FractionRing R)).val) z) ∈ _
  induction z with
  | zero => simpa only [map_zero] using (algebraMap S (S ⊗[R] FractionRing R)).range.zero_mem
  | add z w hz hw =>
    simpa only [map_add] using (algebraMap S (S ⊗[R] FractionRing R)).range.add_mem hz hw
  | tmul s t =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral t.2
    refine ⟨s * algebraMap R S r, ?_⟩
    change (s * algebraMap R S r) ⊗ₜ[R] (1 : FractionRing R) = s ⊗ₜ[R] (t : FractionRing R)
    rw [mul_comm, ← Algebra.smul_def, smul_tmul, Algebra.smul_def, mul_one, hr]
end



namespace Sprint132
noncomputable section
section
variable (R S : Type u) [CommRing R] [IsDomain R] [rNormal : IsIntegrallyClosed R]
  [CommRing S] [Algebra R S] [rEtale : Algebra.IsStandardEtale R S]

private abbrev generic := FractionRing R ⊗[R] S

local instance : Algebra S (generic R S) := Algebra.TensorProduct.rightAlgebra

private theorem generic_denominators :
    Algebra.algebraMapSubmonoid S (nonZeroDivisors R) ≤ nonZeroDivisors S := by
  rintro _ ⟨r, hr, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro s hs
  have h : r • s = 0 := by simpa [Algebra.smul_def, mul_comm] using hs
  exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hr)).mp h

private theorem generic_injective :
    Function.Injective (algebraMap S (generic R S)) :=
  IsLocalization.injective _ (generic_denominators R S)

private theorem generic_normal : IsIntegrallyClosedIn S (generic R S) := by
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨generic_injective R S, ?_⟩
  intro x hx
  let e : generic R S ≃ₐ[S] (S ⊗[R] FractionRing R) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R (FractionRing R) S).toRingEquiv)
      (by intro s; rfl)
  obtain ⟨y, hy⟩ := integral_of_generic_mem (e x) (hx.map e.toAlgHom)
  refine ⟨y, e.injective ?_⟩
  exact (e.commutes y).trans hy

include rNormal rEtale in
theorem standardEtale_domain_normal [IsDomain S] : IsIntegrallyClosed S := by
  let K := generic R S
  letI : IsDomain K :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (generic_denominators R S)
  have : Module.Finite (FractionRing R) K := Algebra.FormallyUnramified.finite_of_free _ _
  letI : Field K := (isField_of_isIntegral_of_isField'
    (R := FractionRing R) (S := K) (Field.toIsField _)).toField
  letI : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (generic_injective R S)
  have : IsFractionRing S K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨⟨a, b⟩, h⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) z
    refine ⟨a, b, (eq_div_iff ?_).mpr h⟩
    exact (IsLocalization.map_units K b).ne_zero
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr (generic_normal R S)

include rNormal rEtale in
theorem standardEtale_domain_near (P : Ideal S) [P.IsPrime] :
    ∃ b ∉ P, IsDomain (Localization.Away b) := by
  classical
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (Ideal.IsPrime.ne_top' (I := P))
    (Ideal.eq_top_of_isUnit_mem P (h ▸ P.zero_mem) isUnit_one)⟩⟩
  let K := generic R S
  obtain ⟨I, hI, L, hL, hAlgebra, e, _⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod (K := FractionRing R) (A := K)).mp
      inferInstance
  letI : Fintype I := Fintype.ofFinite I
  let d (i : I) := e.symm (Pi.single i (1 : L i))
  have hd (i : I) : IsIntegral S (d i) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; norm_num), ?_⟩
    change Polynomial.aeval (d i) (Polynomial.X ^ 2 - Polynomial.X) = 0
    simp only [map_sub, map_pow, Polynomial.aeval_X]
    apply sub_eq_zero.mpr
    apply e.injective
    simp only [map_pow, d, AlgEquiv.apply_symm_apply]
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  let f := algebraMap S K
  choose b hb using fun i => (isIntegrallyClosedIn_iff.mp (generic_normal R S)).2 (hd i)
  have he (i : I) : e (f (b i)) = Pi.single i (1 : L i) := by
    rw [hb i]
    exact e.apply_symm_apply _
  have hsum : ∑ i, b i = 1 := by
    apply (generic_injective R S)
    apply e.injective
    change e (f (∑ i, b i)) = e (f 1)
    rw [map_sum, map_sum, map_one, map_one]
    ext i
    simp only [Finset.sum_apply, he]
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  obtain ⟨i, hi⟩ : ∃ i, b i ∉ P := by
    by_contra! h
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P
      (hsum ▸ P.sum_mem (fun j (_ : j ∈ Finset.univ) => h j)) isUnit_one)
  let a := b i
  let ρ : S →+* L i := (Pi.evalRingHom L i).comp (e.toRingHom.comp f)
  have hρa : ρ a = 1 := by change e (f (b i)) i = _; simp [he]
  have hunit (m : Submonoid.powers a) : IsUnit (ρ m) := by
    obtain ⟨n, hn⟩ := m.2
    rw [← hn, map_pow, hρa, one_pow]
    exact isUnit_one
  let B := Localization.Away a
  let φ : B →+* L i := IsLocalization.lift (M := Submonoid.powers a) hunit
  have hφ (s : S) : φ (algebraMap S B s) = ρ s := IsLocalization.lift_eq hunit s
  have hk (s : S) (hs : ρ s = 0) : a * s = 0 := by
    apply (generic_injective R S)
    apply e.injective
    change e (f (a * s)) = e (f 0)
    rw [map_mul, map_mul, map_zero, map_zero, show e (f a) = _ from he i]
    ext j
    by_cases h : j = i
    · subst j
      change Pi.single i (1 : L i) i * e (f s) i = 0
      simpa [ρ, RingHom.comp_apply] using hs
    · change Pi.single i (1 : L i) j * e (f s) j = 0
      simp [Pi.single_eq_of_ne h]
  refine ⟨a, hi, Function.Injective.isDomain φ ?_⟩
  apply (injective_iff_map_eq_zero φ).mpr
  intro v hv
  obtain ⟨n, s, hvs⟩ := IsLocalization.Away.surj a v
  have hs : ρ s = 0 := by
    have hh := congrArg φ hvs
    simpa [map_mul, hv, hφ] using hh.symm
  have hu : IsUnit (algebraMap S B a) := IsLocalization.Away.algebraMap_isUnit a
  have hsa : algebraMap S B s = 0 := by
    have hh := congrArg (algebraMap S B) (hk s hs)
    rw [map_mul, map_zero] at hh
    exact hu.mul_left_cancel (hh.trans (mul_zero _).symm)
  rw [hsa] at hvs
  exact (hu.pow n).mul_right_cancel (hvs.trans (zero_mul _).symm)

end
end
end Sprint132

namespace Sprint132
noncomputable section

theorem smooth_domain_normal (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [IsDomain A] : IsIntegrallyClosed A := by
  apply IsIntegrallyClosed.of_isLocalization_maximal (fun P => Localization.AtPrime P)
  intro P hP
  letI : P.IsPrime := hP.isPrime
  obtain ⟨f, hf, n, alg, tower, etale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := P)
  let B := Localization.Away f
  let F := MvPolynomial (Fin n) k
  let C := Localization.AtPrime P
  have hf0 : f ≠ 0 := fun h => hf (h.symm ▸ P.zero_mem)
  have hpowers : Submonoid.powers f ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩
    exact (nonZeroDivisors A).pow_mem (mem_nonZeroDivisors_of_ne_zero hf0) n
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hpowers
  letI : IsIntegrallyClosed B := standardEtale_domain_normal F B
  have hm : Submonoid.powers f ≤ P.primeCompl := by
    rintro _ ⟨n, rfl⟩
    exact P.primeCompl.pow_mem hf n
  let a : B →+* C := IsLocalization.Away.lift f
    (IsLocalization.map_units C (⟨f, hf⟩ : P.primeCompl))
  letI : Algebra B C := a.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq _ _ _).symm
  have hC : IsLocalization (P.primeCompl.map (algebraMap A B)) C :=
    IsLocalization.isLocalization_of_submonoid_le B C _ _ hm
  apply isIntegrallyClosed_of_isLocalization C (P.primeCompl.map (algebraMap A B))
  rintro _ ⟨v, hv, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have hv0 := IsLocalization.injective B hpowers (h.trans (map_zero _).symm)
  exact hv (hv0.symm ▸ P.zero_mem)

open TopologicalSpace

theorem affineSections_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] {U : X.Opens} (hU : IsAffineOpen U) :
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      f.appLE ⊤ U (by simp)).hom).Smooth := by
  exact (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (f.smooth_appLE (isAffineOpen_top _) hU (by simp))

theorem local_integral_chart {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ AlgebraicGeometry.IsIntegral (U : Scheme) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let A := Γ(X, U)
  let a : PrimeSpectrum A := hU.isoSpec.hom ⟨x, hx⟩
  haveI : a.asIdeal.IsPrime := a.isPrime
  letI : Algebra k A :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  letI : Algebra.Smooth k A := affineSections_smooth f hU
  obtain ⟨d, hd, n, algebra, tower, etale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := a.asIdeal)
  let B := Localization.Away d
  let bMap : Spec (CommRingCat.of B) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  haveI : IsOpenImmersion bMap := IsOpenImmersion.of_isLocalization d
  obtain ⟨b, hb⟩ : a ∈ Set.range bMap := by
    change a ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range _ d]
    exact hd
  haveI : b.asIdeal.IsPrime := b.isPrime
  obtain ⟨e, he, hdomain⟩ :=
    standardEtale_domain_near (MvPolynomial (Fin n) k) B b.asIdeal
  let E := Localization.Away e
  let eMap : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B E))
  haveI : IsOpenImmersion eMap := IsOpenImmersion.of_isLocalization e
  obtain ⟨w, hw⟩ : b ∈ Set.range eMap := by
    change b ∈ Set.range (PrimeSpectrum.comap (algebraMap B E))
    rw [PrimeSpectrum.localization_away_comap_range _ e]
    exact he
  let m := (eMap ≫ bMap) ≫ hU.fromSpec
  haveI : IsOpenImmersion m := (@IsOpenImmersion.comp _ _ _ (eMap ≫ bMap) hU.fromSpec (IsOpenImmersion.comp eMap bMap) hU.isOpenImmersion_fromSpec)
  have hmx : m w = x := by
    rw [show m w = hU.fromSpec (bMap (eMap w)) from rfl, hw, hb]
    change (hU.isoSpec.hom ≫ hU.fromSpec) ⟨x, hx⟩ = x
    rw [hU.isoSpec_hom_fromSpec]
    rfl
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of E)) :=
    (affine_isIntegral_iff _).mpr hdomain
  exact ⟨m.opensRange, ⟨w, hmx⟩,
    isAffineOpen_opensRange m, IsIntegral.of_isIso m.isoOpensRange.hom⟩

end
end Sprint132

theorem mo368100_monoid_finiteType (R M : Type u) [CommRing R] [CommMonoid M]
    (h : Monoid.FG M) : Algebra.FiniteType R (MonoidAlgebra R M) := by
  obtain ⟨s, hs⟩ := Monoid.fg_def.mp h
  let ι := MonoidAlgebra.of R M
  let ψ := MvPolynomial.aeval (R := R) (fun x : ↥s => ι x)
  have hι (m : M) : ι m ∈ ψ.range := by
    have hm : m ∈ Submonoid.closure (↑s : Set M) := by
      rw [hs]
      trivial
    refine Submonoid.closure_induction (motive := fun x _ => ι x ∈ ψ.range) ?_ ?_ ?_ hm
    · intro x hx
      exact ⟨MvPolynomial.X ⟨x, hx⟩, MvPolynomial.aeval_X _ _⟩
    · rw [map_one]
      exact ψ.range.one_mem
    · intro a b ha hb hma hmb
      rw [map_mul]
      exact ψ.range.mul_mem hma hmb
  apply Algebra.FiniteType.of_surjective ψ
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  intro w _
  refine MonoidAlgebra.induction_on w hι ?_ ?_
  · intro a b ha hb
    exact ψ.range.add_mem ha hb
  · intro r x hx
    rw [Algebra.smul_def]
    exact ψ.range.mul_mem (ψ.range.algebraMap_mem r) hx

theorem mo368100_monoid_map (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [CommMonoid M] (h : Monoid.FG M) (b : M →* A)
    (hb : Algebra.adjoin R (Set.range b) = ⊤) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M)))
    let f := Spec.map (CommRingCat.ofHom (MonoidAlgebra.lift R A M b).toRingHom)
    Flat a ∧ LocallyOfFiniteType a ∧ IsClosedImmersion f := by
  dsimp only
  refine ⟨Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free), ?_, ?_⟩
  · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (mo368100_monoid_finiteType R M h)
  · apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (MonoidAlgebra.lift R A M b)
    apply (AlgHom.range_eq_top _).mp
    apply top_unique
    rw [← hb]
    apply Algebra.adjoin_le
    rintro a ⟨m, rfl⟩
    exact ⟨MonoidAlgebra.of R M m, MonoidAlgebra.lift_of b m⟩

theorem mo368100_monoidEvaluation_comm {R A B M N : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommMonoid M] [CommMonoid N]
    [Algebra R A] [Algebra R B]
    (a : A →ₐ[R] B) (q : M →* N) (μ : M →* A) (ν : N →* B)
    (h : ∀ m : M, ν (q m) = a (μ m)) :
    (MonoidAlgebra.lift R B N ν).comp (MonoidAlgebra.mapDomainAlgHom R R q) =
      a.comp (MonoidAlgebra.lift R A M μ) := by
  let l := (MonoidAlgebra.lift R B N ν).comp (MonoidAlgebra.mapDomainAlgHom R R q)
  let r := a.comp (MonoidAlgebra.lift R A M μ)
  apply AlgHom.ext
  intro x
  change l x = r x
  refine MonoidAlgebra.induction_on (motive := fun y => l y = r y) x ?_ ?_ ?_
  · intro m
    have hq : MonoidAlgebra.mapDomainAlgHom R R q (MonoidAlgebra.of R M m) =
        MonoidAlgebra.of R N (q m) := by
      simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of]
    simpa only [l, r, AlgHom.comp_apply, hq, MonoidAlgebra.lift_of] using h m
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro b x hx
    simp only [map_smul, hx]


namespace Sprint132
noncomputable section
open Opposite TopologicalSpace
variable {X : Scheme.{u}} [IsIntegral X] {G : Type u} [CommGroup G]
  (ev : G →* X.functionFieldˣ) {R : CommRingCat.{u}} (base : X ⟶ Spec R)

def sourceMap {U V : Chart X} (h : U.opens ≤ V.opens) :
    Spec Γ(X, U.opens) ⟶ Spec Γ(X, V.opens) :=
  Spec.map (X.presheaf.map (homOfLE h).op)

@[simp] theorem sourceMap_fromSpec {U V : Chart X} (h : U.opens ≤ V.opens) :
    sourceMap h ≫ V.affine.fromSpec = U.affine.fromSpec :=
  V.affine.map_fromSpec U.affine _

def coeff (U : Chart X) : R ⟶ Γ(X, U.opens) :=
  (Scheme.ΓSpecIso R).inv ≫ base.appLE ⊤ U.opens (by simp)

theorem coeff_res {U V : Chart X} (h : U.opens ≤ V.opens) :
    coeff base V ≫ X.presheaf.map (homOfLE h).op = coeff base U := by
  unfold coeff
  rw [Category.assoc, base.appLE_map (V := V.opens) (V' := U.opens)
    (U := ⊤) (by simp) (homOfLE h).op]

def evaluation (U : Chart X) :
    CommRingCat.of (MonoidAlgebra R (regular ev U)) ⟶ Γ(X, U.opens) :=
  letI : Algebra R Γ(X, U.opens) := (coeff base U).hom.toAlgebra
  CommRingCat.ofHom (MonoidAlgebra.lift R Γ(X, U.opens) _ (evaluate ev U)).toRingHom

def localEmbedding (U : Chart X) : Spec Γ(X, U.opens) ⟶ ambient ev R U :=
  Spec.map (evaluation ev base U)

theorem evaluation_natural {U V : Chart X} (h : U.opens ≤ V.opens) :
    localEmbedding ev base U ≫ ambientMap ev R h =
      sourceMap h ≫ localEmbedding ev base V := by
  letI : Algebra R Γ(X, U.opens) := (coeff base U).hom.toAlgebra
  letI : Algebra R Γ(X, V.opens) := (coeff base V).hom.toAlgebra
  let r : Γ(X, V.opens) →ₐ[R] Γ(X, U.opens) :=
    ⟨(X.presheaf.map (homOfLE h).op).hom, fun a =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (coeff_res base h)) a⟩
  have he := mo368100_monoidEvaluation_comm (R := R) r (restrictM ev h)
    (evaluate ev V) (evaluate ev U) (evaluate_restrict ev h)
  unfold localEmbedding ambientMap sourceMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom he

theorem localEmbedding_preimage {U V : Chart X} (m : regular ev U)
    (h : X.basicOpen (evaluate ev U m) = V.opens)
    (x : Spec Γ(X, U.opens)) :
    localEmbedding ev base U x ∈ Set.range (ambientMap ev R (basic_le ev ⟨m, h⟩)) ↔
      U.affine.fromSpec x ∈ V.opens := by
  rw [(ambientRange ev R m h).2, ← h]
  rw [← Scheme.Hom.mem_preimage, U.affine.fromSpec_preimage_basicOpen]
  change ((evaluation ev base U).hom (MonoidAlgebra.of R (regular ev U) m) ∉
    (show PrimeSpectrum Γ(X, U.opens) from x).asIdeal) ↔ _
  letI : Algebra R Γ(X, U.opens) := (coeff base U).hom.toAlgebra
  have he : (evaluation ev base U).hom (MonoidAlgebra.of R (regular ev U) m) =
      evaluate ev U m :=
    MonoidAlgebra.lift_of (evaluate ev U) m
  rw [he]
  rfl

variable (R) in
def ambientProjection (U : Chart X) : ambient ev R U ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R (regular ev U))))

theorem projection_natural {U V : Chart X} (h : U.opens ≤ V.opens) :
    ambientMap ev R h ≫ ambientProjection ev R V = ambientProjection ev R U := by
  unfold ambientMap ambientProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, MonoidAlgebra.mapDomainRingHom_comp_algebraMap]

def projectionCocone : Cocone (diagram ev R) where
  pt := Spec R
  ι := {
    app := fun U => ambientProjection ev R U
    naturality := by
      intro U V h
      exact (projection_natural ev (basic_le ev (leOfHom h))).trans
        (Category.comp_id (ambientProjection ev R U)).symm }

def projection : colimit (diagram ev R) ⟶ Spec R :=
  colimit.desc _ (projectionCocone (R := R) ev)

@[simp] theorem projection_ι (U : DChart X ev) :
    colimit.ι (diagram ev R) U ≫ projection (R := R) ev =
      ambientProjection ev R U :=
  colimit.ι_desc (projectionCocone (R := R) ev) U


def installed (U : DChart X ev) : Spec Γ(X, U.opens) ⟶ colimit (diagram ev R) :=
  localEmbedding ev base U ≫ colimit.ι (diagram ev R) U

theorem installed_natural {U V : DChart X ev} (h : U ⟶ V) :
    sourceMap (basic_le ev (leOfHom h)) ≫ installed ev base V = installed ev base U := by
  let q := basic_le ev (leOfHom h)
  calc
    _ = (sourceMap q ≫ localEmbedding ev base V) ≫ colimit.ι (diagram ev R) V := by
      exact (Category.assoc _ _ _).symm
    _ = (localEmbedding ev base U ≫ (diagram ev R).map h) ≫ colimit.ι (diagram ev R) V :=
      congrArg (fun t => t ≫ colimit.ι (diagram ev R) V)
        (evaluation_natural ev base q).symm
    _ = installed ev base U := by
      exact (Category.assoc _ _ _).trans (congrArg
        (fun t => localEmbedding ev base U ≫ t) (colimit.w (diagram ev R) h))

theorem installed_mem_chart {U V : DChart X ev} (x : Spec Γ(X, U.opens)) :
    installed ev base U x ∈ Set.range (colimit.ι (diagram ev R) V) →
      U.affine.fromSpec x ∈ V.opens := by
  rintro ⟨y, hy⟩
  have hxy : colimit.ι (diagram ev R) U (localEmbedding ev base U x) =
      colimit.ι (diagram ev R) V y := hy.symm
  obtain ⟨T, f, g, z, hz, _⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram ev R)).mp hxy
  obtain ⟨m, hm⟩ : basic ev T U := leOfHom f
  apply basic_le ev (leOfHom g)
  apply (localEmbedding_preimage ev base m hm x).mp
  exact ⟨z, hz⟩

abbrev sourceCover {J : Type u} (A : J → DChart X ev) (cov : ∀ x : X, ∃ j, x ∈ (A j).opens) :
    X.OpenCover where
  I₀ := J
  X j := Spec Γ(X, (A j).opens)
  f j := (A j).affine.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => by
      obtain ⟨j, hj⟩ := cov x
      exact ⟨j, (A j).affine.range_fromSpec.symm ▸ hj⟩, inferInstance⟩

theorem sourceCompat {J : Type u} (A : J → DChart X ev)
    (cov : ∀ x : X, ∃ j, x ∈ (A j).opens)
    (hov : ∀ (i j : J) (x : X), x ∈ (A i).opens → x ∈ (A j).opens →
      ∃ T : DChart X ev, T ≤ A i ∧ T ≤ A j ∧ x ∈ T.opens) (i j : J) :
    let C := sourceCover ev A cov
    pullback.fst (C.f i) (C.f j) ≫ installed ev base (A i) =
      pullback.snd (C.f i) (C.f j) ≫ installed ev base (A j) := by
  dsimp only
  let C := sourceCover ev A cov
  haveI : IsOpenImmersion (C.f i) := C.map_prop i
  haveI : IsOpenImmersion (C.f j) := C.map_prop j
  let pi := pullback.fst (C.f i) (C.f j)
  let pj := pullback.snd (C.f i) (C.f j)
  haveI : IsOpenImmersion pi := inferInstanceAs (IsOpenImmersion (pullback.fst (C.f i) (C.f j)))
  change pi ≫ installed ev base (A i) = pj ≫ installed ev base (A j)
  apply Scheme.hom_ext_of_forall
  intro z
  let x := C.f i (pi z)
  have he : x = C.f j (pj z) := by
    change (pi ≫ C.f i) z = (pj ≫ C.f j) z
    rw [pullback.condition]
  have hi : x ∈ (A i).opens := by
    change x ∈ ((A i).opens : Set X)
    rw [← (A i).affine.range_fromSpec]
    exact ⟨pi z, rfl⟩
  have hj : x ∈ (A j).opens := by
    change x ∈ ((A j).opens : Set X)
    rw [he, ← (A j).affine.range_fromSpec]
    exact ⟨pj z, rfl⟩
  obtain ⟨T, ht, hu, hx⟩ := hov i j x hi hj
  let l := sourceMap (basic_le ev ht)
  let r := sourceMap (basic_le ev hu)
  have hl : l ≫ C.f i = T.affine.fromSpec := sourceMap_fromSpec _
  have hr : r ≫ C.f j = T.affine.fromSpec := sourceMap_fromSpec _
  let a := pullback.lift l r (hl.trans hr.symm)
  obtain ⟨t, htx⟩ : x ∈ Set.range T.affine.fromSpec := by
    rwa [T.affine.range_fromSpec]
  have ha : a t = z := by
    apply pi.isOpenEmbedding.injective
    apply (C.f i).isOpenEmbedding.injective
    change ((a ≫ pi) ≫ C.f i) t = x
    rw [show a ≫ pi = l from pullback.lift_fst _ _ _, hl]
    exact htx
  haveI hopen : IsOpenImmersion a := by
    haveI : IsOpenImmersion (l ≫ C.f i) := hl.symm ▸ inferInstanceAs (IsOpenImmersion T.affine.fromSpec)
    haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l (C.f i)
    haveI : IsOpenImmersion (a ≫ pi) := by rwa [show a ≫ pi = l from pullback.lift_fst _ _ _]
    exact IsOpenImmersion.of_comp a pi
  refine ⟨a.opensRange, ⟨t, ha⟩, ?_⟩
  apply (cancel_epi a.isoOpensRange.hom).mp
  simp only [Scheme.Hom.isoOpensRange_hom_ι_assoc]
  rw [← Category.assoc a pi, ← Category.assoc a pj,
    show a ≫ pi = l from pullback.lift_fst _ _ _, show a ≫ pj = r from pullback.lift_snd _ _ _]
  exact (installed_natural ev base (homOfLE ht)).trans
    (installed_natural ev base (homOfLE hu)).symm

end
end Sprint132


namespace Sprint132
noncomputable section
open Opposite TopologicalSpace
variable {X : Scheme.{u}} [IsIntegral X] {G : Type u} [CommGroup G]
  (ev : G →* X.functionFieldˣ) {R : CommRingCat.{u}} (base : X ⟶ Spec R)

theorem ambient_assembly {J : Type u} [Finite J] (A : J → DChart X ev)
    (cov : ∀ x : X, ∃ j, x ∈ (A j).opens)
    (hov : ∀ (i j : J) (x : X), x ∈ (A i).opens → x ∈ (A j).opens →
      ∃ T : DChart X ev, T ≤ A i ∧ T ≤ A j ∧ x ∈ T.opens)
    (fin : ∀ j, Monoid.FG (regular ev (A j)))
    (closed : ∀ j, IsClosedImmersion (localEmbedding ev base (A j))) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec R) (i : X ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i := by
  let F := diagram ev R
  let ι (j : J) := colimit.ι F (A j)
  let C := sourceCover ev A cov
  let iFull := C.glueMorphisms (fun j => installed ev base (A j)) (sourceCompat ev base A cov hov)
  have he (j : J) : C.f j ≫ iFull = localEmbedding ev base (A j) ≫ ι j :=
    C.ι_glueMorphisms _ _ j
  let V : (colimit F).Opens := ⨆ j, (ι j).opensRange
  let v (j : J) : ambient ev R (A j) ⟶ V :=
    IsOpenImmersion.lift V.ι (ι j) (by
      rw [Scheme.Opens.range_ι]
      exact le_iSup (fun j => (ι j).opensRange) j)
  have hv (j : J) : v j ≫ V.ι = ι j := IsOpenImmersion.lift_fac _ _ _
  haveI (j : J) : IsOpenImmersion (v j) :=
    have : IsOpenImmersion (v j ≫ V.ι) := (hv j).symm ▸ inferInstanceAs (IsOpenImmersion (ι j))
    IsOpenImmersion.of_comp (v j) V.ι
  let D : (V : Scheme.{u}).OpenCover := {
    I₀ := J
    X j := ambient ev R (A j)
    f j := v j
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, inferInstance⟩
      intro q
      obtain ⟨j, z, hz⟩ := Opens.mem_iSup.mp q.2
      refine ⟨j, z, V.ι.isOpenEmbedding.injective ?_⟩
      change (v j ≫ V.ι) z = _
      rwa [hv] }
  have hImage : Set.range iFull ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨j, z, rfl⟩ := C.exists_eq x
    change (C.f j ≫ iFull) z ∈ V
    rw [he j]
    exact Opens.mem_iSup.mpr ⟨j, _, rfl⟩
  let i := IsOpenImmersion.lift V.ι iFull hImage
  let g := V.ι ≫ projection (R := R) ev
  have hg (j : J) : D.f j ≫ g = ambientProjection ev R (A j) := by
    change v j ≫ V.ι ≫ _ = _
    rw [← Category.assoc, hv j]
    exact projection_ι ev (A j)
  have hi (j : J) : C.f j ≫ i = localEmbedding ev base (A j) ≫ D.f j := by
    change C.f j ≫ i = localEmbedding ev base (A j) ≫ v j
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, Category.assoc, IsOpenImmersion.lift_fac, hv j, he j]
  have hf : Flat g := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) D).mpr
    change ∀ j : J, Flat (v j ≫ g)
    intro j
    change Flat (D.f j ≫ g)
    rw [hg j]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free)
  have hft : LocallyOfFiniteType g := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) D).mpr
    change ∀ j : J, LocallyOfFiniteType (v j ≫ g)
    intro j
    change LocallyOfFiniteType (D.f j ≫ g)
    rw [hg j]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (mo368100_monoid_finiteType _ _ (fin j)))
  have hq : QuasiCompact g := by
    apply (quasiCompact_iff_compactSpace g).mpr
    letI : Finite D.I₀ := inferInstanceAs (Finite J)
    letI (j : D.I₀) : CompactSpace (D.X j) :=
      inferInstanceAs (CompactSpace (PrimeSpectrum (MonoidAlgebra R (regular ev (A j)))))
    exact D.compactSpace
  have hc : IsClosedImmersion i := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover D).mpr
    change ∀ j : J, IsClosedImmersion (pullback.snd i (v j))
    intro j
    haveI : IsOpenImmersion (C.f j) := C.map_prop j
    have hr : i ⁻¹ᵁ (D.f j).opensRange = (C.f j).opensRange := by
      ext x
      change i x ∈ Set.range (D.f j) ↔ x ∈ Set.range (C.f j)
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨k, z, rfl⟩ := C.exists_eq x
        change C.f k z ∈ Set.range (A j).affine.fromSpec
        rw [(A j).affine.range_fromSpec]
        apply installed_mem_chart ev base (U := A k) (V := A j)
        refine ⟨y, ?_⟩
        have h := congrArg (fun z : V => V.ι z) hy
        change ((v j) ≫ V.ι) y = ((C.f k ≫ i) ≫ V.ι) z at h
        rw [hv j, Category.assoc, IsOpenImmersion.lift_fac, he k] at h
        exact h
      · rintro ⟨y, rfl⟩
        refine ⟨localEmbedding ev base (A j) y, ?_⟩
        change (localEmbedding ev base (A j) ≫ D.f j) y = (C.f j ≫ i) y
        rw [hi]
    have hpb : IsPullback (C.f j) (localEmbedding ev base (A j)) i (D.f j) :=
      (IsOpenImmersion.isPullback _ _ _ _ (hi j) hr).flip
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hpb.isoPullback.hom _,
      hpb.isoPullback_hom_snd]
    exact closed j
  exact ⟨V, g, i, hf, hft, hq, hc⟩

end
end Sprint132

abbrev mo368100Base (n : ℕ) : CommRingCat.{u} :=
  .of (ULift.{u} (ZMod n))

def mo368100Reduction (p : ℕ) : mo368100Base (p ^ 2) ⟶ mo368100Base p :=
  CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp
      ((ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).comp
        ULift.ringEquiv.toRingHom))

theorem mo368100Reduction_surj (p : ℕ) :
    Function.Surjective (mo368100Reduction.{u} p).hom :=
  ULift.ringEquiv.symm.surjective.comp
    ((ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0))).comp
      ULift.ringEquiv.surjective)

def mo368100_integerCone {ι κ : Type*} (F : (ι → ℤ) →+ (κ → ℤ)) :
    AddSubmonoid (ι → ℤ) where
  carrier := {z | 0 ≤ F z}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change 0 ≤ F a at ha
    change 0 ≤ F b at hb
    change 0 ≤ F (a + b)
    rw [map_add]
    exact add_nonneg ha hb

def mo368100_signedCoordinates (ι κ : Type*) :
    ((ι ⊕ ι ⊕ κ) → ℕ) →+ (ι → ℤ) where
  toFun z i := (z (.inl i) : ℤ) - z (.inr (.inl i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp; ring

def mo368100_slackCoordinates (ι κ : Type*) :
    ((ι ⊕ ι ⊕ κ) → ℕ) →+ (κ → ℤ) where
  toFun z i := z (.inr (.inr i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem mo368100_integerCone_fg {ι κ : Type*} [Finite ι] [Finite κ]
    (F : (ι → ℤ) →+ (κ → ℤ)) : (mo368100_integerCone F).FG := by
  let signed := mo368100_signedCoordinates ι κ
  let slack := mo368100_slackCoordinates ι κ
  let L : ((ι ⊕ ι ⊕ κ) → ℕ) →+ (κ → ℤ) := F.comp signed - slack
  let S : AddSubmonoid ((ι ⊕ ι ⊕ κ) → ℕ) :=
    { carrier := {z | L z = 0}
      zero_mem' := map_zero _
      add_mem' := fun {a b} ha hb => by
        change L (a + b) = 0
        rw [map_add, show L a = 0 from ha, show L b = 0 from hb, add_zero] }
  have hS : S.FG := by
    letI := Fintype.ofFinite (ι ⊕ ι ⊕ κ)
    apply AddSubmonoid.fg_of_subtractive
    intro x hx y hxy
    change L x = 0 at hx
    change L (x + y) = 0 at hxy
    change L y = 0
    simpa only [map_add, hx, zero_add] using hxy
  have hEq : S.map signed = mo368100_integerCone F := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      change 0 ≤ F (signed a)
      change L a = 0 at ha
      have hh : F (signed a) = slack a := sub_eq_zero.mp ha
      rw [hh]
      intro j
      exact Int.natCast_nonneg _
    · intro hz
      change 0 ≤ F z at hz
      let a : (ι ⊕ ι ⊕ κ) → ℕ :=
        Sum.elim (fun i => (z i).toNat)
          (Sum.elim (fun i => (-z i).toNat) (fun j => (F z j).toNat))
      have hza : signed a = z := by
        funext i
        change ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) = z i
        omega
      refine ⟨a, ?_, hza⟩
      change L a = 0
      apply sub_eq_zero.mpr
      change F (signed a) = slack a
      rw [hza]
      funext j
      exact (Int.toNat_of_nonneg (hz j)).symm
  rw [← hEq]
  exact hS.map signed

theorem mo368100_sharedBasicOpen {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {x : X} (hx : x ∈ U ⊓ V) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)),
      x ∈ X.basicOpen a ∧ X.basicOpen a = X.basicOpen b ∧ X.basicOpen a ≤ U ⊓ V := by
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := U ⊓ V) ⟨x, hx⟩ hx.1
  let W := X.basicOpen f
  have hWU : W ≤ U := hf.trans inf_le_left
  have hWV : W ≤ V := hf.trans inf_le_right
  obtain ⟨b, hb, hxb⟩ := hV.exists_basicOpen_le (V := W) ⟨x, hxf⟩ (hWV hxf)
  let b' : Γ(X, W) := (X.presheaf.map (homOfLE hWV).op).hom b
  letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have hloc : IsLocalization.Away f Γ(X, W) := hU.isLocalization_basicOpen f
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f b'
  have hb' : X.basicOpen b' = X.basicOpen b := by
    change X.basicOpen ((X.presheaf.map (homOfLE hWV).op).hom b) = _
    rw [X.basicOpen_res, inf_eq_right.mpr hb]
  have hunit : IsUnit ((algebraMap Γ(X, U) Γ(X, W)) f) :=
    IsLocalization.map_units Γ(X, W) (⟨f, ⟨1, pow_one f⟩⟩ : Submonoid.powers f)
  have hleft := congrArg (fun z : Γ(X, W) => X.basicOpen z) ha
  change X.basicOpen (b' * (algebraMap Γ(X, U) Γ(X, W) f) ^ n) =
    X.basicOpen (algebraMap Γ(X, U) Γ(X, W) a) at hleft
  rw [X.basicOpen_mul, X.basicOpen_of_isUnit (hunit.pow _), hb',
    inf_eq_left.mpr hb] at hleft
  change X.basicOpen b = X.basicOpen ((X.presheaf.map (homOfLE hWU).op).hom a) at hleft
  rw [X.basicOpen_res] at hleft
  have heq : X.basicOpen (f * a) = X.basicOpen b := by
    rw [X.basicOpen_mul]
    exact hleft.symm
  refine ⟨f * a, b, ?_, heq, ?_⟩
  · rw [heq]
    exact hxb
  · rw [heq]
    exact hb.trans hf

def mo368100Overlap {X : Scheme.{u}} (U V : X.Opens) : Type u :=
  { fg : Γ(X, U) × Γ(X, V) //
    X.basicOpen fg.1 = X.basicOpen fg.2 ∧ X.basicOpen fg.1 ≤ U ⊓ V }

theorem mo368100_finiteSharedBasicCover {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hc : IsCompact (↑(U ⊓ V) : Set X)) :
    ∃ s : Finset (mo368100Overlap U V),
      (↑(U ⊓ V) : Set X) = ⋃ a ∈ s, (↑(X.basicOpen a.1.1) : Set X) := by
  let O (a : mo368100Overlap U V) : Set X := ↑(X.basicOpen a.1.1)
  have hs : (↑(U ⊓ V) : Set X) ⊆ ⋃ a, O a := by
    intro x hx
    obtain ⟨f, g, hx, hfg, hle⟩ := mo368100_sharedBasicOpen hU hV hx
    exact Set.mem_iUnion.mpr ⟨⟨(f, g), hfg, hle⟩, hx⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover O (fun a => (X.basicOpen a.1.1).isOpen) hs
  refine ⟨s, le_antisymm hs ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_, hx⟩ := Set.mem_iUnion.mp ha
  exact a.2.2 hx


theorem mo368100_regularMonoid_fg {A K ι κ : Type u} [CommRing A] [CommRing K]
    [Finite ι] [Finite κ] (j : A →+* K) (ev : Multiplicative (ι → ℤ) →* Kˣ)
    (F : (ι → ℤ) →+ (κ → ℤ))
    (hf : ∀ z, (ev (Multiplicative.ofAdd z) : K) ∈ j.range ↔ 0 ≤ F z) :
    (mo368100_regularMonoid j ev).FG := by
  have heq : mo368100_regularMonoid j ev = (mo368100_integerCone F).toSubmonoid := by
    ext x
    exact hf (Multiplicative.toAdd x)
  rw [heq]
  exact (AddSubmonoid.fg_iff_mul_fg _).mp (mo368100_integerCone_fg F)

def mo368100_latticeEval {ι K : Type u} [Fintype ι] [CommGroup K]
    (f : ι → K) : Multiplicative (ι → ℤ) →* K where
  toFun z := ∏ i, f i ^ (Multiplicative.toAdd z i)
  map_one' := by simp
  map_mul' x y := by
    change (∏ i, f i ^ (Multiplicative.toAdd x i + Multiplicative.toAdd y i)) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

theorem mo368100_latticeEval_single {ι K : Type u} [Fintype ι] [DecidableEq ι]
    [CommGroup K] (f : ι → K) (i : ι) :
    mo368100_latticeEval f
        (Multiplicative.ofAdd (fun j => if j = i then (1 : ℤ) else 0)) = f i := by
  change (∏ j, f j ^ (if j = i then (1 : ℤ) else 0)) = f i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem mo368100_dvrExponents (B : Type u) (K : Type v)
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field K] [Algebra B K] [IsFractionRing B K] :
    ∃ e : Kˣ →* Multiplicative ℤ,
      ∀ x : Kˣ, (x : K) ∈ (algebraMap B K).range ↔ 0 ≤ Multiplicative.toAdd (e x) := by
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal B)
  have hn (x : Kˣ) : val (x : K) ≠ 0 := (map_ne_zero val).2 x.ne_zero
  let w (x : Kˣ) : Multiplicative ℤ := WithZero.unzero (hn x)
  have hw (x : Kˣ) : (w x : WithZero (Multiplicative ℤ)) = val (x : K) :=
    WithZero.coe_unzero (hn x)
  have h1 : w 1 = 1 := by
    apply WithZero.coe_injective
    rw [hw, Units.val_one, map_one, WithZero.coe_one]
  have hm (x y : Kˣ) : w (x * y) = w x * w y := by
    apply WithZero.coe_injective
    rw [WithZero.coe_mul, hw, hw, hw, Units.val_mul, map_mul]
  let e : Kˣ →* Multiplicative ℤ :=
    { toFun := fun x => (w x)⁻¹
      map_one' := by rw [h1, inv_one]
      map_mul' := by intro x y; rw [hm, mul_inv] }
  refine ⟨e, fun x => ?_⟩
  change _ ↔ (1 : Multiplicative ℤ) ≤ (w x)⁻¹
  rw [one_le_inv']
  have hv : w x ≤ 1 ↔ val (x : K) ≤ 1 := by
    rw [← hw x, ← WithZero.coe_one, WithZero.coe_le_coe]
  rw [hv]
  constructor
  · rintro ⟨b, hb⟩
    have hh : (x : K) ∈ Subring.map (algebraMap B K) ⊤ := ⟨b, trivial, hb⟩
    rw [IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring] at hh
    exact hh
  · exact IsDiscreteValuationRing.exists_lift_of_le_one

theorem mo368100_fgFromDvrFamily {A K ι κ : Type u}
    [CommRing A] [Field K] [Finite ι] [Finite κ]
    (j : A →+* K) (ev : Multiplicative (ι → ℤ) →* Kˣ) (B : κ → Type u)
    [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, IsDiscreteValuationRing (B i)]
    [∀ i, Algebra (B i) K] [∀ i, IsFractionRing (B i) K]
    (h : ∀ z : ι → ℤ, (ev (Multiplicative.ofAdd z) : K) ∈ j.range ↔
      ∀ i, (ev (Multiplicative.ofAdd z) : K) ∈ (algebraMap (B i) K).range) :
    (mo368100_regularMonoid j ev).FG := by
  classical
  choose e he using fun i => mo368100_dvrExponents (B i) K
  let F : (ι → ℤ) →+ (κ → ℤ) :=
    { toFun := fun z i => Multiplicative.toAdd (e i (ev (Multiplicative.ofAdd z)))
      map_zero' := by
        funext i
        change Multiplicative.toAdd (e i (ev 1)) = 0
        rw [map_one, map_one]
        rfl
      map_add' := by
        intro a b
        funext i
        change Multiplicative.toAdd (e i (ev (Multiplicative.ofAdd a * Multiplicative.ofAdd b))) =
          Multiplicative.toAdd (e i (ev (Multiplicative.ofAdd a))) +
            Multiplicative.toAdd (e i (ev (Multiplicative.ofAdd b)))
        rw [map_mul, map_mul]
        rfl }
  apply mo368100_regularMonoid_fg j ev F
  intro z
  exact (h _).trans (forall_congr' fun i => he i _)

section
variable {A : Type u} {K : Type v} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

def mo368100Denominator (y : K) : Ideal A where
  carrier := {a | ∃ b : A, algebraMap A K b = algebraMap A K a * y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by simp only [map_add, ha, hb, add_mul]⟩
  smul_mem' := by
    rintro a b ⟨b', hb⟩
    exact ⟨a * b', by simp only [smul_eq_mul, map_mul, hb, mul_assoc]⟩

theorem mo368100_denominator_not_bot (y : K) : mo368100Denominator (A := A) y ≠ ⊥ := by
  obtain ⟨⟨b, a⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors A) y
  have hb : (a : A) ∈ mo368100Denominator (A := A) y :=
    ⟨b, ha.symm.trans (mul_comm _ _)⟩
  intro he
  rw [he, Ideal.mem_bot] at hb
  exact nonZeroDivisors.ne_zero a.2 hb

theorem mo368100_determinant [IsNoetherianRing A] [IsIntegrallyClosed A]
    {y : K} (hy : y ∉ (algebraMap A K).range) :
    ∃ a : A, a ∈ mo368100Denominator (A := A) y ∧
      ∃ b : A, algebraMap A K b = algebraMap A K a * y ∧
        b ∉ mo368100Denominator (A := A) y := by
  classical
  by_contra! h
  let L : A →ₗ[A] K := Algebra.linearMap A K
  let D := mo368100Denominator (A := A) y
  let N : Submodule A K := Submodule.map L D
  have hN : N ≠ ⊥ := by
    intro he
    have hh := Submodule.map_injective_of_injective
      (f := L) (IsFractionRing.injective A K)
      (he.trans (Submodule.map_bot L).symm)
    exact mo368100_denominator_not_bot y hh
  have hfg : N.FG := (IsNoetherian.noetherian D).map L
  apply hy
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply isIntegral_of_smul_mem_submodule N hN hfg
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := (show a ∈ mo368100Denominator (A := A) y from ha)
  exact ⟨b, h a ha b hb, hb.trans (mul_comm _ _)⟩

theorem mo368100_height_of_denominator [IsNoetherianRing A] [IsIntegrallyClosed A]
    {y : K} (hy : y ∉ (algebraMap A K).range)
    (hp : (mo368100Denominator (A := A) y).IsPrime) :
    (mo368100Denominator (A := A) y).height ≤ 1 := by
  let P := mo368100Denominator (A := A) y
  obtain ⟨a, ha, b, hab, hb⟩ := mo368100_determinant hy
  let I := Ideal.span ({a} : Set A)
  have hI : I ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have hmin : P ∈ I.minimalPrimes := by
    refine ⟨⟨hp, hI⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ hQP c hc
    obtain ⟨d, hd⟩ := (show c ∈ mo368100Denominator (A := A) y from hc)
    have hbc : b * c = a * d := by
      apply IsFractionRing.injective A K
      rw [map_mul, map_mul, hab, hd]
      ring
    have hbcQ : b * c ∈ Q := hbc ▸ Q.mul_mem_right d (hIQ (Ideal.mem_span_singleton_self a))
    exact (hQ.mem_or_mem hbcQ).resolve_left (fun h => hb (hQP h))
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I P hmin

theorem mo368100_prime_denominator [IsNoetherianRing A]
    {x : K} (hx : x ∉ (algebraMap A K).range) :
    ∃ a : A, let y := algebraMap A K a * x
      y ∉ (algebraMap A K).range ∧ (mo368100Denominator (A := A) y).IsPrime := by
  let S : Set (Ideal A) := {I | ∃ a : A, let y := algebraMap A K a * x
    y ∉ (algebraMap A K).range ∧ I = mo368100Denominator (A := A) y}
  have hS : S.Nonempty := by
    refine ⟨mo368100Denominator (A := A) x, 1, ?_⟩
    simpa only [map_one, one_mul, and_true] using hx
  let hWF : WellFoundedGT (Ideal A) := IsNoetherian.wellFoundedGT (R := A) (M := A) inferInstance
  obtain ⟨P, ⟨a, ha, rfl⟩, hP⟩ := hWF.wf.has_min S hS
  let y := algebraMap A K a * x
  change y ∉ (algebraMap A K).range at ha
  refine ⟨a, ha, Ideal.isPrime_iff.mpr ⟨?_, ?_⟩⟩
  · intro h
    have h1 : (1 : A) ∈ mo368100Denominator (A := A) y := by rw [h]; trivial
    apply ha
    obtain ⟨b, hb⟩ := h1
    exact ⟨b, by simpa using hb⟩
  · intro b c hbc
    by_cases hc : c ∈ mo368100Denominator (A := A) y
    · exact Or.inr hc
    let z := algebraMap A K c * y
    have hz : z ∉ (algebraMap A K).range := hc
    let Q := mo368100Denominator (A := A) z
    have hQS : Q ∈ S := by
      refine ⟨c * a, ?_, ?_⟩
      · simpa only [map_mul, mul_assoc, ← show z = _ from rfl, y] using hz
      · simp only [map_mul, mul_assoc, Q, z, y]
    have hle : mo368100Denominator (A := A) y ≤ Q := by
      rintro d ⟨e, he⟩
      exact ⟨c * e, by simp only [map_mul, he, z]; ring⟩
    have hEq : Q = mo368100Denominator (A := A) y :=
      by
        by_contra hne
        exact hP Q hQS (lt_of_le_of_ne hle (Ne.symm hne))
    apply Or.inl
    rw [← hEq]
    obtain ⟨d, hd⟩ := hbc
    exact ⟨d, by simpa only [map_mul, mul_assoc, z] using hd⟩

theorem mo368100_dvr_of_denominator [IsNoetherianRing A] [IsIntegrallyClosed A]
    {y : K} (hy : y ∉ (algebraMap A K).range)
    [(mo368100Denominator (A := A) y).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (mo368100Denominator (A := A) y)) := by
  let P := mo368100Denominator (A := A) y
  let B := Localization.AtPrime P
  let j := algebraMap A B
  obtain ⟨a, ha, b, hab, hb⟩ := mo368100_determinant hy
  have ha0 : a ≠ 0 := by
    intro he
    have hb0 : b = 0 := (IsFractionRing.injective A K) (by simp [hab, he])
    exact hb (hb0.symm ▸ P.zero_mem)
  have hj : Function.Injective j := by
    apply IsLocalization.injective (M := P.primeCompl)
    intro c hc
    exact mem_nonZeroDivisors_of_ne_zero (fun he => hc (he.symm ▸ P.zero_mem))
  let I := Ideal.span ({j a} : Set B)
  have heq : Ideal.map j P = I := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      change j c ∈ I
      obtain ⟨d, hd⟩ := (show c ∈ mo368100Denominator (A := A) y from hc)
      have hbc : b * c = a * d := by
        apply IsFractionRing.injective A K
        rw [map_mul, map_mul, hab, hd]
        ring
      have hunit : IsUnit (j b) := (IsLocalization.AtPrime.isUnit_to_map_iff B P b).mpr hb
      apply (I.unit_mul_mem_iff_mem hunit).mp
      rw [← map_mul, hbc, map_mul]
      exact I.mul_mem_right (j d) (Ideal.mem_span_singleton_self _)
    · apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem j ha)
  have hmax : IsLocalRing.maximalIdeal B = I :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P B).symm.trans heq
  have hmem : j a ∈ IsLocalRing.maximalIdeal B :=
    hmax.symm ▸ Ideal.mem_span_singleton_self _
  have hnF : ¬ IsField B := by
    intro hF
    letI : Field B := hF.toField
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem
      ((isUnit_iff_ne_zero).2 (fun he => ha0 (hj (he.trans j.map_zero.symm))))
  have hprincipal : Submodule.IsPrincipal (IsLocalRing.maximalIdeal B) := by
    rw [hmax]
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE B hnF).out 4 0).mp hprincipal

end

theorem mo368100_minimalPrimesFinite {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : I.minimalPrimes.Finite := by
  classical
  let wf : WellFoundedGT (Ideal A) := IsNoetherian.wellFoundedGT (R := A) (M := A) inferInstance
  refine wf.wf.induction (C := fun J : Ideal A => J.minimalPrimes.Finite) I ?_
  intro I ih
  by_cases hp : I.IsPrime
  · apply (Set.finite_singleton I).subset
    intro P hP
    exact Set.mem_singleton_iff.mpr (le_antisymm (hP.2 ⟨hp, le_rfl⟩ hP.1.2) hP.1.2)
  by_cases ht : I = ⊤
  · convert Set.finite_empty using 1
    ext P
    constructor
    · intro hP
      exact (hP.1.1.ne_top (top_le_iff.mp (ht ▸ hP.1.2))).elim
    · exact False.elim
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
    by_contra! h
    apply hp (Ideal.isPrime_iff.mpr ⟨ht, ?_⟩)
    intro x y hxy
    by_cases hx : x ∈ I
    · exact Or.inl hx
    · exact Or.inr (h x y hxy hx)
  let J (x : A) := I ⊔ Ideal.span {x}
  have hJ (x : A) (hx : x ∉ I) : I < J x :=
    lt_of_le_not_ge le_sup_left (fun h => hx
      (h ((show Ideal.span {x} ≤ J x from le_sup_right) (Ideal.mem_span_singleton_self x))))
  refine ((ih (J a) (hJ a ha)).union (ih (J b) (hJ b hb))).subset ?_
  intro P hP
  have h (x : A) (hx : x ∈ P) : P ∈ (J x).minimalPrimes := by
    refine ⟨⟨hP.1.1, sup_le hP.1.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩, ?_⟩
    intro Q hQ hQP
    exact hP.2 ⟨hQ.1, le_sup_left.trans hQ.2⟩ hQP
  exact (hP.1.1.mem_or_mem (hP.1.2 hab)).imp (h a) (h b)

theorem mo368100_mem_minimalPrimes_of_height {A : Type u} [CommRing A] [IsDomain A]
    {P : Ideal A} [P.IsPrime] (hp : P.height ≤ 1) {a : A} (ha : a ∈ P) (ha0 : a ≠ 0) :
    P ∈ (Ideal.span ({a} : Set A)).minimalPrimes := by
  refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)⟩, ?_⟩
  intro Q hQ hQP
  by_contra hn
  letI : Q.IsPrime := hQ.1
  have hlt : Q.height < (1 : ℕ∞) :=
    (Ideal.height_le_iff (n := 1)).mp hp Q hQ.1 (lt_of_le_not_ge hQP hn)
  have heq : Q.height ≤ (0 : ℕ∞) := by
    cases he : Q.height with
    | top => simp [he] at hlt
    | coe n =>
      have hn : n < 1 := by exact_mod_cast (show (n : ℕ∞) < 1 from he ▸ hlt)
      simp [Nat.lt_one_iff.mp hn]
  have hne : (⊥ : Ideal A) < Q := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro hQb
    have hh := hQ.2 (Ideal.mem_span_singleton_self a)
    exact ha0 (Ideal.mem_bot.mp (hQb ▸ hh))
  have hbot := (Ideal.height_le_iff (n := 0)).mp heq ⊥ (by infer_instance) hne
  exact (not_lt_of_ge (show (0 : ℕ∞) ≤ (⊥ : Ideal A).height from zero_le)) hbot

section
variable {A : Type u} {K : Type v} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

theorem mo368100_fractionRingAtPrime (P : Ideal A) [P.IsPrime] :
    ∃ j : Localization.AtPrime P →+* K,
      j.comp (algebraMap A (Localization.AtPrime P)) = algebraMap A K ∧
      (letI : Algebra (Localization.AtPrime P) K := j.toAlgebra
       IsFractionRing (Localization.AtPrime P) K) := by
  let B := Localization.AtPrime P
  let l := algebraMap A B
  have hh (s : P.primeCompl) : IsUnit (algebraMap A K s) := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h
    exact s.2 ((IsFractionRing.injective A K (h.trans (map_zero _).symm)).symm ▸ P.zero_mem)
  let j : B →+* K := IsLocalization.lift (M := P.primeCompl) hh
  have hj (a : A) : j (l a) = algebraMap A K a := IsLocalization.lift_eq hh a
  have hzero (b : B) (hb : j b = 0) : b = 0 := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl b
    change b * l s = l a at hs
    have ha := congrArg j hs
    rw [map_mul, hb, zero_mul, hj] at ha
    rw [IsFractionRing.injective A K (ha.symm.trans (map_zero _).symm), map_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_right (IsLocalization.map_units B s).ne_zero
  have hji : Function.Injective j := by
    intro b c hbc
    apply sub_eq_zero.mp
    exact hzero (b - c) (by rw [map_sub, hbc, sub_self])
  refine ⟨j, RingHom.ext hj, ?_⟩
  letI : Algebra B K := j.toAlgebra
  constructor
  constructor
  · intro s
    exact isUnit_iff_ne_zero.mpr (fun hz => nonZeroDivisors.ne_zero s.2
      (hji (hz.trans (map_zero j).symm)))
  · intro x
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
    have hn : l s ≠ 0 := by
      intro h
      have hh := congrArg j h
      rw [hj, map_zero] at hh
      exact nonZeroDivisors.ne_zero s.2
        (IsFractionRing.injective A K (hh.trans (map_zero _).symm))
    refine ⟨⟨l a, ⟨l s, mem_nonZeroDivisors_of_ne_zero hn⟩⟩, ?_⟩
    change x * j (l s) = j (l a)
    rwa [hj, hj]
  · intro b c h
    exact ⟨1, by rw [hji h]⟩

theorem mo368100_outside_localization {a : A} {x : K}
    [hp : (mo368100Denominator (A := A) (algebraMap A K a * x)).IsPrime] :
    let P := mo368100Denominator (A := A) (algebraMap A K a * x)
    ∀ j : Localization.AtPrime P →+* K,
      j.comp (algebraMap A (Localization.AtPrime P)) = algebraMap A K →
      x ∉ j.range := by
  dsimp only
  intro j hj ⟨b, hb⟩
  let P := mo368100Denominator (A := A) (algebraMap A K a * x)
  obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj P.primeCompl b
  have h : x * algebraMap A K s = algebraMap A K c := by
    have h' := congrArg j hs
    simpa only [map_mul, hb, ← RingHom.comp_apply, hj] using h'
  apply s.2
  refine ⟨a * c, ?_⟩
  rw [map_mul, ← h]
  ring

end

section
variable {A K ι : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Fintype ι]

theorem mo368100_dvr_if_denominator (P : Ideal A) [P.IsPrime]
    (h : ∃ y : K, y ∉ (algebraMap A K).range ∧ P = mo368100Denominator y) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  obtain ⟨y, hy, rfl⟩ := h
  exact mo368100_dvr_of_denominator hy

theorem mo368100_normalRegularMonoid_fg (g : ι → Kˣ) :
    (mo368100_regularMonoid (algebraMap A K) (mo368100_latticeEval g)).FG := by
  classical
  let w (e : ι × Bool) : Kˣ := if e.2 then g e.1 else (g e.1)⁻¹
  have hw (e : ι × Bool) :
      ∃ (d : nonZeroDivisors A) (a : A), (w e : K) * algebraMap A K d = algebraMap A K a := by
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) (w e : K)
    exact ⟨d, a, h⟩
  choose d a ha using hw
  let T : Set (Ideal A) := ⋃ e : ι × Bool,
    (Ideal.span ({(d e : A)} : Set A)).minimalPrimes
  have hT : T.Finite := Set.finite_iUnion fun e => mo368100_minimalPrimesFinite _
  let S : Set (Ideal A) :=
    { P | P ∈ T ∧ P.IsPrime ∧
        ∃ y : K, y ∉ (algebraMap A K).range ∧ P = mo368100Denominator y }
  let κ := ↥S
  have hS : S.Finite := hT.subset (fun _ hP => hP.1)
  have _ : Finite κ := hS
  letI (P : κ) : (P : Ideal A).IsPrime := P.2.2.1
  let B (P : κ) := Localization.AtPrime (P : Ideal A)
  letI (P : κ) : IsDiscreteValuationRing (B P) :=
    mo368100_dvr_if_denominator (P : Ideal A) P.2.2.2
  choose j hj hfrac using fun P : κ => mo368100_fractionRingAtPrime (K := K) (P : Ideal A)
  letI (P : κ) : Algebra (B P) K := (j P).toAlgebra
  letI (P : κ) : IsFractionRing (B P) K := hfrac P
  apply mo368100_fgFromDvrFamily _ _ B
  intro z
  let x : Kˣ := mo368100_latticeEval g (Multiplicative.ofAdd z)
  change (x : K) ∈ (algebraMap A K).range ↔ ∀ P : κ, (x : K) ∈ (j P).range
  constructor
  · rintro ⟨b, hb⟩ P
    exact ⟨algebraMap A (B P) b, (RingHom.congr_fun (hj P) b).trans hb⟩
  · intro hx
    by_contra hn
    obtain ⟨b, hby, hbp⟩ := mo368100_prime_denominator (A := A) (K := K) hn
    let y := algebraMap A K b * (x : K)
    let P := mo368100Denominator (A := A) y
    letI : P.IsPrime := hbp
    obtain ⟨jP, hjP, _⟩ := mo368100_fractionRingAtPrime (K := K) P
    have hout := mo368100_outside_localization (a := b) (x := (x : K)) jP hjP
    have hP : P ∈ T := by
      by_contra hPt
      have hd (e : ι × Bool) : (d e : A) ∉ P := by
        intro he
        have hmin := mo368100_mem_minimalPrimes_of_height
          (mo368100_height_of_denominator hby hbp) he (nonZeroDivisors.ne_zero (d e).2)
        exact hPt (Set.mem_iUnion.mpr ⟨e, hmin⟩)
      have hr (e : ι × Bool) : (w e : K) ∈ jP.range := by
        let l := algebraMap A (Localization.AtPrime P)
        have hl (c : A) : jP (l c) = algebraMap A K c := RingHom.congr_fun hjP c
        let s : P.primeCompl := ⟨d e, hd e⟩
        let r := IsLocalization.mk' (Localization.AtPrime P) (a e) s
        have hne : algebraMap A K (d e : A) ≠ 0 := by
          intro h
          exact nonZeroDivisors.ne_zero (d e).2
            (IsFractionRing.injective A K (h.trans (map_zero _).symm))
        refine ⟨r, mul_right_cancel₀ hne ?_⟩
        have hs : r * l (d e) = l (a e) :=
          IsLocalization.mk'_spec (Localization.AtPrime P) (a e) s
        simpa only [map_mul, hl, ← ha e] using congrArg jP hs
      apply hout
      change ((∏ i, g i ^ z i : Kˣ) : K) ∈ jP.range
      let vK : Kˣ →* K :=
        { toFun := fun x => (x : K)
          map_one' := Units.val_one
          map_mul' := Units.val_mul }
      change vK (∏ i, g i ^ z i) ∈ jP.range
      rw [map_prod]
      apply jP.range.prod_mem
      intro i _
      have hpos : (g i : K) ∈ jP.range := by simpa [w] using hr (i, true)
      have hneg : (((g i)⁻¹ : Kˣ) : K) ∈ jP.range := by
        simpa [w] using hr (i, false)
      change ((g i ^ (z i : ℤ) : Kˣ) : K) ∈ jP.range
      cases hzi : z i with
      | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
          using jP.range.pow_mem hpos n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
        exact jP.range.pow_mem hneg (n + 1)
    let Q : κ := ⟨P, hP, hbp, y, hby, rfl⟩
    exact mo368100_outside_localization (a := b) (x := (x : K)) (j Q) (hj Q) (hx Q)

end


namespace Sprint132
noncomputable section
open CategoryTheory TopologicalSpace Opposite
variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
variable {p : ℕ} [Fact p.Prime]

def baseOverSquare (f : X ⟶ Spec (mo368100Base p)) :
    X ⟶ Spec (mo368100Base (p ^ 2)) :=
  f ≫ Spec.map (mo368100Reduction p)

instance reduction_finiteType :
    LocallyOfFiniteType (Spec.map (mo368100Reduction.{u} p)) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.FiniteType.of_surjective _ (mo368100Reduction_surj _))

theorem chart_finiteType (f : X ⟶ Spec (mo368100Base p)) [Smooth f] (U : Chart X) :
    letI : Algebra (mo368100Base (p ^ 2)) Γ(X, U.opens) :=
      (coeff (baseOverSquare f) U).hom.toAlgebra
    Algebra.FiniteType (mo368100Base (p ^ 2)) Γ(X, U.opens) := by
  let R := mo368100Base (p ^ 2)
  let b := baseOverSquare f
  haveI : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType
    (f ≫ Spec.map (mo368100Reduction p)))
  have ht := LocallyOfFiniteType.finiteType_appLE b (isAffineOpen_top _) U.affine (by simp)
  have hc : (coeff b U).hom.FiniteType :=
    RingHom.FiniteType.comp ht (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)
  letI : Algebra R Γ(X, U.opens) := (coeff b U).hom.toAlgebra
  exact RingHom.finiteType_algebraMap.mpr hc

def addUnit (z : X.functionField) : X.functionFieldˣ := by
  classical
  exact if h : z = 0 then 1 else Units.mk0 z h

theorem addUnit_ne_zero {z : X.functionField} (h : z ≠ 0) :
    (addUnit z : X.functionField) = z := by classical simp [addUnit, h]

theorem eval_lattice {ι : Type u} [Fintype ι] [DecidableEq ι]
    (v : ι → X.functionFieldˣ) (U : Chart X) (a : Γ(X, U.opens)) (i : ι)
    (hi : (v i : X.functionField) = (X.germToFunctionField U.opens).hom a) :
    ∃ m : regular (mo368100_latticeEval v) U,
      evaluate (mo368100_latticeEval v) U m = a := by
  let m := Multiplicative.ofAdd (fun j => if j = i then (1 : ℤ) else 0)
  have hm := mo368100_latticeEval_single v i
  have ha : (mo368100_latticeEval v m : X.functionField) =
      (X.germToFunctionField U.opens).hom a := by
    rw [show mo368100_latticeEval v m = v i from hm, hi]
  let w : regular (mo368100_latticeEval v) U := ⟨m, a, ha.symm⟩
  exact ⟨w, X.germToFunctionField_injective U.opens
    ((evaluate_germ (mo368100_latticeEval v) U w).trans ha)⟩

theorem eval_surj_from_generators {G : Type u} [CommGroup G]
    (ev : G →* X.functionFieldˣ) {R : CommRingCat.{u}} (b : X ⟶ Spec R) (U : Chart X)
    (s : Finset Γ(X, U.opens))
    (hs : letI : Algebra R Γ(X, U.opens) := (coeff b U).hom.toAlgebra
      Algebra.adjoin R (↑s : Set Γ(X, U.opens)) = ⊤)
    (he : ∀ a ∈ s, a ≠ 0 → ∃ m, evaluate ev U m = a) :
    IsClosedImmersion (localEmbedding ev b U) := by
  letI : Algebra R Γ(X, U.opens) := (coeff b U).hom.toAlgebra
  apply IsClosedImmersion.spec_of_surjective
  change Function.Surjective (MonoidAlgebra.lift R Γ(X, U.opens) _ (evaluate ev U))
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_le
  intro a ha
  by_cases h : a = 0
  · rw [h]; exact (AlgHom.range _).zero_mem
  · obtain ⟨m, rfl⟩ := he a ha h
    exact ⟨MonoidAlgebra.of R _ m, MonoidAlgebra.lift_of (evaluate ev U) m⟩

set_option maxHeartbeats 450000 in
private theorem from_finite_charts (f : X ⟶ Spec (mo368100Base p)) [Smooth f]
    {J : Type u} [Fintype J] (A : J → Chart X) (cov : ∀ x : X, ∃ j, x ∈ (A j).opens)
    (gen : ∀ j, Finset Γ(X, (A j).opens))
    (hgen : ∀ j,
      letI : Algebra (mo368100Base (p ^ 2)) Γ(X, (A j).opens) :=
        (coeff (baseOverSquare f) (A j)).hom.toAlgebra
      Algebra.adjoin (mo368100Base (p ^ 2)) (↑(gen j) : Set Γ(X, (A j).opens)) = ⊤)
    (overlap : ∀ i j, Finset (mo368100Overlap (A i).opens (A j).opens))
    (hoverlap : ∀ i j, (((A i).opens ⊓ (A j).opens : X.Opens) : Set X) =
      ⋃ c ∈ overlap i j, (X.basicOpen c.1.1 : Set X)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (mo368100Base (p ^ 2))) (i : X ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i := by
  classical
  let b := baseOverSquare f
  let indices₁ := Σ j : J, ↥(gen j)
  let indices₂ := Σ i j : J, ↥(overlap i j) × Bool
  let ι : Type u := indices₁ ⊕ indices₂
  letI : Fintype indices₁ := inferInstanceAs (Fintype (Σ j : J, ↥(gen j)))
  letI : Fintype indices₂ := inferInstanceAs (Fintype (Σ i j : J, ↥(overlap i j) × Bool))
  letI : Fintype ι := inferInstanceAs (Fintype (indices₁ ⊕ indices₂))
  letI : DecidableEq ι := Classical.decEq ι
  let val₁ (t : indices₁) : X.functionFieldˣ :=
    addUnit ((X.germToFunctionField (A t.1).opens).hom t.2.1)
  let val₂ (t : indices₂) : X.functionFieldˣ :=
    if t.2.2.2 then
      addUnit ((X.germToFunctionField (A t.1).opens).hom t.2.2.1.1.1.1)
    else
      addUnit ((X.germToFunctionField (A t.2.1).opens).hom t.2.2.1.1.1.2)
  let val : ι → X.functionFieldˣ := Sum.elim val₁ val₂
  let ev := mo368100_latticeEval val
  let A₀ (j : J) : DChart X ev := ⟨A j⟩
  have covers_overlap (i j : J) (x : X) (hi : x ∈ (A i).opens) (hj : x ∈ (A j).opens) :
      ∃ U : DChart X ev, U ≤ A₀ i ∧ U ≤ A₀ j ∧ x ∈ U.opens := by
    have hab : x ∈ (((A i).opens ⊓ (A j).opens : X.Opens) : Set X) := ⟨hi, hj⟩
    rw [hoverlap i j] at hab
    obtain ⟨c, hc, hxc⟩ : ∃ c ∈ overlap i j, x ∈ (X.basicOpen c.1.1 : Set X) := by
      simpa only [Set.mem_iUnion, exists_prop] using hab
    let a : Γ(X, (A i).opens) := c.1.1
    let d : Γ(X, (A j).opens) := c.1.2
    have hd : X.basicOpen a = X.basicOpen d := c.2.1
    have hg₁ : (X.germToFunctionField (A i).opens).hom a ≠ 0 := by
      intro h
      have ha0 := (X.germToFunctionField_injective (A i).opens) (h.trans (map_zero _).symm)
      rw [show c.1.1 = a from rfl, ha0, X.basicOpen_zero] at hxc
      exact hxc
    have hg₂ : (X.germToFunctionField (A j).opens).hom d ≠ 0 := by
      intro h
      have hd0 := (X.germToFunctionField_injective (A j).opens) (h.trans (map_zero _).symm)
      rw [show c.1.1 = a from rfl, hd, hd0, X.basicOpen_zero] at hxc
      exact hxc
    obtain ⟨m, hm⟩ := eval_lattice val (A i) a (.inr ⟨i, j, ⟨c, hc⟩, true⟩)
      (by simpa only [val, val₂, Sum.elim_inr, if_true] using addUnit_ne_zero hg₁)
    obtain ⟨l, hl⟩ := eval_lattice val (A j) d (.inr ⟨i, j, ⟨c, hc⟩, false⟩)
      (by simpa only [val, val₂, Sum.elim_inr, Bool.false_eq_true, if_false] using addUnit_ne_zero hg₂)
    let W : DChart X ev := ⟨⟨X.basicOpen a, (A i).affine.basicOpen a, ⟨⟨x, hxc⟩⟩⟩⟩
    exact ⟨W, ⟨m, by rw [hm]⟩, ⟨l, by rw [hl]; exact hd.symm⟩, hxc⟩
  have finite_charts (j : J) : Monoid.FG (regular ev (A j)) := by
    let U := (A j).opens
    letI : Algebra (mo368100Base p) Γ(X, U) := (coeff f (A j)).hom.toAlgebra
    letI : Algebra.Smooth (mo368100Base p) Γ(X, U) := affineSections_smooth f (A j).affine
    haveI : IsIntegrallyClosed Γ(X, U) := smooth_domain_normal (mo368100Base p) _
    haveI : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing (mo368100Base p) _
    letI : IsFractionRing Γ(X, U) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U (A j).affine
    exact (Monoid.fg_iff_submonoid_fg _).mpr (mo368100_normalRegularMonoid_fg val)
  have immersion (j : J) : IsClosedImmersion (localEmbedding ev b (A j)) := by
    apply eval_surj_from_generators ev b (A j) (gen j) (hgen j)
    intro a ha hn
    have hg : (X.germToFunctionField (A j).opens).hom a ≠ 0 := by
      intro h
      apply hn
      exact (X.germToFunctionField_injective (A j).opens) (h.trans (map_zero _).symm)
    exact eval_lattice val (A j) a (.inl ⟨j, ⟨a, ha⟩⟩)
      (by simpa only [val, val₁, Sum.elim_inl] using addUnit_ne_zero hg)
  exact ambient_assembly ev b A₀ cov covers_overlap finite_charts immersion

private theorem finite_overlaps [QuasiSeparatedSpace X] {J : Type u} (A : J → Chart X) :
    ∃ (patches : ∀ i j, Finset (mo368100Overlap (A i).opens (A j).opens)),
      ∀ i j, (((A i).opens ⊓ (A j).opens : X.Opens) : Set X) =
        ⋃ c ∈ patches i j, (X.basicOpen c.1.1 : Set X) := by
  classical
  have ht (i j : J) : ∃ t : Finset (mo368100Overlap (A i).opens (A j).opens),
      (((A i).opens ⊓ (A j).opens : X.Opens) : Set X) =
        ⋃ c ∈ t, (X.basicOpen c.1.1 : Set X) := by
    let U := (A i).opens
    let V := (A j).opens
    have hu : IsAffineOpen U := (A i).affine
    have hv : IsAffineOpen V := (A j).affine
    have hc : IsCompact ((U : Set X) ∩ (V : Set X)) :=
      IsCompact.inter_of_isOpen hu.isCompact hv.isCompact U.isOpen V.isOpen
    exact mo368100_finiteSharedBasicCover hu hv hc
  choose t ht' using ht
  exact ⟨t, ht'⟩

private theorem finite_source_cover [CompactSpace X] :
    ∃ (J : Type u) (_ : Fintype J) (A : J → Chart X),
      ∀ x : X, ∃ j, x ∈ (A j).opens := by
  classical
  have each (x : X) : ∃ U : Chart X, x ∈ U.opens := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU, ⟨⟨x, hx⟩⟩⟩, hx⟩
  let T (x : X) := (each x).choose
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((T x).opens : Set X))
    (fun x => (T x).opens.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (each x).choose_spec⟩)
  refine ⟨↥s, inferInstance, fun j => T j.1, ?_⟩
  intro x
  obtain ⟨j, hj, hjx⟩ : ∃ j, j ∈ s ∧ x ∈ ((T j).opens : Set X) := by
    simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ x)
  exact ⟨⟨j, hj⟩, hjx⟩

private theorem finite_coordinate_generators (f : X ⟶ Spec (mo368100Base p))
    [Smooth f] (U : Chart X) :
    letI : Algebra (mo368100Base (p ^ 2)) Γ(X, U.opens) :=
      (coeff (baseOverSquare f) U).hom.toAlgebra
    ∃ s : Finset Γ(X, U.opens), Algebra.adjoin (mo368100Base (p ^ 2)) (↑s : Set Γ(X, U.opens)) = ⊤ := by
  letI : Algebra (mo368100Base (p ^ 2)) Γ(X, U.opens) :=
    (coeff (baseOverSquare f) U).hom.toAlgebra
  exact (chart_finiteType f U).out

set_option maxHeartbeats 450000 in
theorem integral_case (f : X ⟶ Spec (mo368100Base p)) [Smooth f] [IsProper f] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (mo368100Base (p ^ 2))) (i : X ⟶ Y),
      Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  obtain ⟨J, hJ, A, cov⟩ := finite_source_cover (X := X)
  letI : Fintype J := hJ
  obtain ⟨overlap, hoverlap⟩ := finite_overlaps A
  let gen (j : J) := (finite_coordinate_generators f (A j)).choose
  exact from_finite_charts f A cov gen
    (fun j => (finite_coordinate_generators f (A j)).choose_spec) overlap hoverlap

end
end Sprint132


namespace Sprint132
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {X : Scheme.{u}}

theorem component_neighborhood (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    IsAffineOpen U ∧ AlgebraicGeometry.IsIntegral (U : Scheme)) {C : Set X}
    (hC : C ∈ irreducibleComponents X) (x : X) (hx : x ∈ C) :
    ∃ U : X.Opens, x ∈ U ∧ (U : Set X) ⊆ C := by
  obtain ⟨U, hxU, _, hInt⟩ := h x
  haveI : AlgebraicGeometry.IsIntegral (U : Scheme) := hInt
  have hU : IsIrreducible (U : Set X) := isIrreducible_iff_irreducibleSpace.mpr
    (inferInstanceAs (IrreducibleSpace (U : Scheme)))
  obtain ⟨D, hD, hUD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hU
  have hCD : C ⊆ D := (subset_closure_inter_of_isPreirreducible_of_isOpen
    hC.1.2 U.isOpen ⟨x, hx, hxU⟩).trans
      ((isClosed_of_mem_irreducibleComponents D hD).closure_subset_iff.mpr
        (Set.inter_subset_right.trans hUD))
  have he : D = C := le_antisymm (hC.2 hD.1 hCD) hCD
  exact ⟨U, hxU, he ▸ hUD⟩

theorem components_disjoint (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    IsAffineOpen U ∧ AlgebraicGeometry.IsIntegral (U : Scheme)) :
    Pairwise (fun C D : irreducibleComponents X => Disjoint C.1 D.1) := by
  intro C D hCD
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨U, hxU, hUC⟩ := component_neighborhood h C.2 x hx
  have hDC : D.1 ⊆ C.1 := (subset_closure_inter_of_isPreirreducible_of_isOpen
    D.2.1.2 U.isOpen ⟨x, hy, hxU⟩).trans
      ((isClosed_of_mem_irreducibleComponents C.1 C.2).closure_subset_iff.mpr
        (Set.inter_subset_right.trans hUC))
  exact hCD (Subtype.ext (le_antisymm (D.2.2 C.2.1 hDC) hDC))

abbrev componentCover {J : Type u} (B : J → Scheme.{u}) : (∐ B).OpenCover where
  I₀ := J
  X := B
  f := Sigma.ι B
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun j => inferInstance⟩
    intro x
    obtain ⟨j, z, hz⟩ := (sigmaOpenCover B).exists_eq x
    exact ⟨j, z, hz⟩

theorem coproductClosed {J : Type u} (A B : J → Scheme.{u})
    (i : ∀ j, A j ⟶ B j) [∀ j, IsClosedImmersion (i j)] :
    IsClosedImmersion (Sigma.desc fun j => i j ≫ Sigma.ι B j) := by
  let k := Sigma.desc fun j => i j ≫ Sigma.ι B j
  have hk (j : J) : Sigma.ι A j ≫ k = i j ≫ Sigma.ι B j := Sigma.ι_desc _ j
  change IsClosedImmersion k
  apply (IsZariskiLocalAtTarget.iff_of_openCover (componentCover B)).mpr
  change ∀ j : J, IsClosedImmersion (pullback.snd k (Sigma.ι B j))
  intro j
  have hr : k ⁻¹ᵁ (Sigma.ι B j).opensRange = (Sigma.ι A j).opensRange := by
    ext x
    obtain ⟨l, y, rfl⟩ := (componentCover A).exists_eq x
    change k (Sigma.ι A l y) ∈ Set.range (Sigma.ι B j) ↔
      Sigma.ι A l y ∈ Set.range (Sigma.ι A j)
    have hpoint : k (Sigma.ι A l y) = Sigma.ι B l (i l y) :=
      congrArg (fun h : A l ⟶ ∐ B => h y) (hk l)
    rw [hpoint]
    change (∃ z, Sigma.ι B j z = Sigma.ι B l (i l y)) ↔
      (∃ z, Sigma.ι A j z = Sigma.ι A l y)
    constructor <;> rintro ⟨z, hz⟩
    · obtain rfl : j = l := congrArg Sigma.fst ((sigmaι_eq_iff B j l _ _).mp hz)
      exact ⟨y, rfl⟩
    · obtain rfl : j = l := congrArg Sigma.fst ((sigmaι_eq_iff A j l _ _).mp hz)
      exact ⟨i j y, rfl⟩
  have hpb : IsPullback (Sigma.ι A j) (i j) k (Sigma.ι B j) :=
    (IsOpenImmersion.isPullback _ _ _ _ (hk j) hr).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    hpb.isoPullback.hom _, hpb.isoPullback_hom_snd]
  infer_instance

end
end Sprint132

theorem OMA.solution : type_of% @OMA.S_mo_368100.main := by
  classical
  intro p hp X f hf
  letI : Fact p.Prime := ⟨hp⟩
  letI : Smooth f := hf.1
  letI : IsProper f := hf.2
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have each (x : X) := Sprint132.local_integral_chart f x
  have each_copy := each
  choose W hx hWa hWi using each_copy
  let C : X.OpenCover := {
    I₀ := X
    X x := (W x : Scheme)
    f x := (W x).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, ⟨⟨x, hx x⟩, rfl⟩⟩, inferInstance⟩ }
  letI (x : C.I₀) : AlgebraicGeometry.IsIntegral (C.X x) := hWi x
  letI (x : C.I₀) : IsReduced (C.X x) := inferInstance
  letI : IsReduced X := IsReduced.of_openCover X C
  let J := irreducibleComponents X
  let U (j : J) : X.Opens :=
    ⟨j.1, isOpen_iff_mem_nhds.mpr fun x hx =>
      let ⟨V, hxV, hV⟩ := Sprint132.component_neighborhood each j.2 x hx
      Filter.mem_of_superset (V.isOpen.mem_nhds hxV) hV⟩
  let A (j : J) : Scheme := U j
  let a (j : J) : A j ⟶ X := (U j).ι
  haveI (j : J) : IrreducibleSpace (A j) := isIrreducible_iff_irreducibleSpace.mp j.2.1
  haveI (j : J) : AlgebraicGeometry.IsIntegral (A j) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI (j : J) : IsOpenImmersion (a j) := inferInstanceAs (IsOpenImmersion ((U j).ι))
  haveI (j : J) : IsClosedImmersion (a j) := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [show Set.range (a j) = j.1 from Subtype.range_coe]
    exact isClosed_of_mem_irreducibleComponents j.1 j.2
  have per (j : J) := Sprint132.integral_case (a j ≫ f)
  choose Y g i hy using per
  haveI : IsOpenImmersion (Sigma.desc a) :=
    isOpenImmersion_sigmaDesc A a (by
      intro j k hjk
      simpa only [Function.onFun_apply, show ∀ j, Set.range (a j) = j.1 from
        fun j => Subtype.range_coe] using Sprint132.components_disjoint each hjk)
  have he : IsIso (Sigma.desc a) := by
    apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro x
    have hj : x ∈ irreducibleComponent x := mem_irreducibleComponent
    let j : J := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    let xj : A j := ⟨x, hj⟩
    refine ⟨Sigma.ι A j xj, ?_⟩
    exact congrArg (fun m : A j ⟶ X => m xj) (Sigma.ι_desc a j)
  let G := Sigma.desc g
  let k := Sigma.desc fun j => i j ≫ Sigma.ι Y j
  have hflat : Flat G := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (Sprint132.componentCover Y)).mpr
    change ∀ j : J, Flat (Sigma.ι Y j ≫ G)
    intro j
    exact (Sigma.ι_desc g j).symm ▸ (hy j).1
  have hft : LocallyOfFiniteType G := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
      (Sprint132.componentCover Y)).mpr
    change ∀ j : J, LocallyOfFiniteType (Sigma.ι Y j ≫ G)
    intro j
    exact (Sigma.ι_desc g j).symm ▸ (hy j).2.1
  have hq : QuasiCompact G := by
    apply (quasiCompact_iff_compactSpace G).mpr
    letI : Finite J := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    letI (j : J) : QuasiCompact (g j) := (hy j).2.2.1
    letI (j : (Sprint132.componentCover Y).I₀) : CompactSpace ((Sprint132.componentCover Y).X j) :=
      QuasiCompact.compactSpace_of_compactSpace (g j)
    exact (Sprint132.componentCover Y).compactSpace
  haveI (j : J) : IsClosedImmersion (i j) := (hy j).2.2.2
  haveI : IsClosedImmersion k := Sprint132.coproductClosed A Y i
  exact ⟨∐ Y, G, inv (Sigma.desc a) ≫ k, hflat, hft, hq, inferInstance⟩
