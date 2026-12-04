module

public import OriginalClaim

@[expose] public section

open Cardinal

universe u v w

namespace OMA.Mo98619

lemma countable_prime (F : Type u) [Field F] (hF : (⊥ : Subfield F) = ⊤) :
    Countable F := by
  obtain ⟨p, hp⟩ := CharP.exists F
  letI : CharP F p := hp
  rcases CharP.char_is_prime_or_zero F p with hp' | rfl
  · letI : Fact p.Prime := ⟨hp'⟩
    letI : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
    have h := (Subfield.bot_eq_of_zMod_algebra (K := F) p).symm.trans hF
    exact (RingHom.fieldRange_eq_top_iff.mp h).countable
  · letI := CharP.charP_to_charZero F
    have h := (Subfield.bot_eq_of_charZero (K := F)).symm.trans hF
    exact (RingHom.fieldRange_eq_top_iff.mp h).countable

lemma rational_cardinal (F : Type u) [Field F] [Countable F] (X : Type v)
    [Infinite X] :
    #(FractionRing (MvPolynomial X F)) = lift.{u} #X := by
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max_lift]
  have hX : ℵ₀ ≤ lift.{u} #X := by simpa using Cardinal.aleph0_le_mk X
  have hF : lift.{v} #F ≤ ℵ₀ := by
    simpa using (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable F))
  rw [max_eq_right (hF.trans hX), max_eq_left hX]

lemma lifted_cardinal_le {I : Type v} {A : Type max u v} (f : I → A)
    (hf : Function.Injective f) : Cardinal.lift.{u} (Cardinal.mk I) ≤ Cardinal.mk A := by
  let g : ULift.{u} I → A := fun x => f x.down
  have hg : Function.Injective g := fun x y h => ULift.ext (hf h)
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hg

lemma prime_mem (F : Type u) [Field F] (hF : (⊥ : Subfield F) = ⊤)
    {K : Type w} [Field K] (f : F →+* K) (S : Subfield K) (a : F) : f a ∈ S := by
  change a ∈ S.comap f
  exact (show (⊤ : Subfield F) ≤ S.comap f from hF ▸ bot_le) (by trivial)


open MvPolynomial

lemma poly_specialize {F : Type u} [Field F] {X : Type v}
    {L : Type w} [Field L] (f : F →+* L) (x : X → L)
    (hinj : Function.Injective (eval₂Hom f x)) (S : Subfield L) [Infinite S]
    (fc : ∀ a, f a ∈ S) (T : Finset X) (hx : ∀ i ∈ T, x i ∈ S)
    (p : MvPolynomial X F) (hp : p ≠ 0) :
    ∃ y : X → S, (∀ i ∈ T, (y i : L) = x i) ∧
      eval₂Hom (f.codRestrict S fc) y p ≠ 0 := by
  classical
  let c : F →+* S := f.codRestrict S fc
  let z : X → MvPolynomial X S := fun i =>
    if h : i ∈ T then C ⟨x i, hx i h⟩ else MvPolynomial.X i
  let g : MvPolynomial X F →+* MvPolynomial X S := eval₂Hom (C.comp c) z
  have he : (eval₂Hom S.subtype x).comp g = eval₂Hom f x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, c]
    · intro i
      by_cases hi : i ∈ T <;> simp [g, z, hi]
  have hg : g p ≠ 0 := by
    intro hz
    apply hp
    apply hinj
    rw [← he]
    simp [hz]
  obtain ⟨y, hy⟩ : ∃ y : X → S, eval y (g p) ≠ 0 := by
    by_contra! h
    exact hg (MvPolynomial.funext fun y => by simpa using h y)
  let y' : X → S := fun i => if h : i ∈ T then ⟨x i, hx i h⟩ else y i
  have he' : (eval y).comp g = eval₂Hom c y' := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g]
    · intro i
      by_cases hi : i ∈ T <;> simp [g, z, y', hi]
  refine ⟨y', fun i hi => by simp [y', hi], ?_⟩
  rw [← he']
  exact hy

lemma fraction_support {F : Type u} [Field F] {X : Type v}
    (a : FractionRing (MvPolynomial X F)) :
    ∃ p q : MvPolynomial X F, q ≠ 0 ∧
      a = algebraMap _ _ p / algebraMap _ _ q := by
  obtain ⟨p, q, hq, ha⟩ := IsFractionRing.div_surjective (MvPolynomial X F) a
  exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, ha.symm⟩

lemma generated_units {R A : Type*} [CommRing R] [CommRing A] {I : Type*}
    (f : R →+* A) (q : I → R) (hq : ∀ i, IsUnit (f (q i)))
    (d : Submonoid.closure (Set.range q)) : IsUnit (f d) := by
  obtain ⟨d, hd⟩ := d
  change IsUnit (f d)
  induction hd using Submonoid.closure_induction with
  | mem d hd =>
    obtain ⟨i, rfl⟩ := hd
    exact hq i
  | one => simp
  | mul x y hx hy ihx ihy => simpa only [map_mul] using ihx.mul ihy

lemma lift_fraction {R K : Type*} [CommRing R] [Field K] (M : Submonoid R)
    (f : R →+* K) (h : ∀ d : M, IsUnit (f d)) (p : R) (q : M) :
    (IsLocalization.lift (S := Localization M) h) (IsLocalization.mk' _ p q) = f p / f q := by
  apply (eq_div_iff (isUnit_iff_ne_zero.mp (h q))).mpr
  have he := congrArg (IsLocalization.lift (S := Localization M) h)
    (IsLocalization.mk'_spec (Localization M) p q)
  simpa only [map_mul, IsLocalization.lift_eq] using he

-- Keep the variables supporting the two parameters fixed during specialization.
set_option maxHeartbeats 600000 in
lemma finite_specialization {F : Type u} [Field F] {X : Type v}
    {L : Type w} [Field L] (hF : (⊥ : Subfield F) = ⊤)
    (e : FractionRing (MvPolynomial X F) ≃+* L) (a b : L) :
    ∃ T : Finset X,
      ∀ (S : Subfield L) [Infinite S],
        (∀ i ∈ T, e (algebraMap (MvPolynomial X F) _ (MvPolynomial.X i)) ∈ S) →
        ∀ (n : ℕ) (y z : L), y ^ 2 + y * z + a * z ^ 2 = b - a ^ n →
          ∃ y' z' : L, y' ∈ S ∧ z' ∈ S ∧
            y' ^ 2 + y' * z' + a * z' ^ 2 = b - a ^ n := by
  classical
  let R := MvPolynomial X F
  let k := e.toRingHom.comp (algebraMap R (FractionRing R))
  let f := k.comp (MvPolynomial.C : F →+* R)
  let x : X → L := fun i => k (MvPolynomial.X i)
  have hk : Function.Injective k :=
    e.injective.comp (FaithfulSMul.algebraMap_injective R (FractionRing R))
  have hk' : eval₂Hom f x = k := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [eval₂Hom_C]
      rfl
    · intro i
      simp [x]
  have repp (w : L) : ∃ p q : R, q ≠ 0 ∧ w = k p / k q := by
    obtain ⟨p, q, hq, h⟩ := fraction_support (e.symm w)
    exact ⟨p, q, hq, by simpa [k, map_div₀] using congrArg e h⟩
  obtain ⟨pa, qa, hqa, ha⟩ := repp a
  obtain ⟨pb, qb, hqb, hb⟩ := repp b
  let T := pa.vars ∪ qa.vars ∪ pb.vars ∪ qb.vars
  refine ⟨T, ?_⟩
  intro S _ hs n y z h
  obtain ⟨py, qy, hqy, hy⟩ := repp y
  obtain ⟨pz, qz, hqz, hz⟩ := repp z
  let fc := prime_mem F hF f S
  have hinj : Function.Injective (eval₂Hom f x) := by rw [hk']; exact hk
  obtain ⟨v, hv, hq⟩ := poly_specialize f x hinj S fc T hs
    (qa * qb * qy * qz) (mul_ne_zero (mul_ne_zero (mul_ne_zero hqa hqb) hqy) hqz)
  let ev : R →+* S := eval₂Hom (f.codRestrict S fc) v
  have hev : S.subtype.comp ev = eval₂Hom f (fun i => (v i : L)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [ev]
  have hkeep (p : R) (hp : p.vars ⊆ T) : S.subtype (ev p) = k p := by
    change (S.subtype.comp ev) p = _
    rw [hev, ← hk']
    exact eval₂Hom_congr' rfl (fun i hi _ => hv i (hp hi)) rfl
  let q : Fin 4 → R := ![qa, qb, qy, qz]
  let M := Submonoid.closure (Set.range q)
  have hunit (i : Fin 4) : IsUnit (k (q i)) := by
    apply isUnit_iff_ne_zero.mpr
    intro hq0
    have h0 := hk (hq0.trans (map_zero k).symm)
    fin_cases i <;> simp [q, hqa, hqb, hqy, hqz] at h0
  have hunit' (i : Fin 4) : IsUnit (ev (q i)) := by
    apply isUnit_iff_ne_zero.mpr
    change ev (qa * qb * qy * qz) ≠ 0 at hq
    have hh := hq
    simp only [map_mul, mul_ne_zero_iff] at hh
    fin_cases i
    · exact hh.1.1.1
    · exact hh.1.1.2
    · exact hh.1.2
    · exact hh.2
  let l : Localization M →+* L := IsLocalization.lift (generated_units k q hunit)
  let l' : Localization M →+* S := IsLocalization.lift (generated_units ev q hunit')
  have hl : Function.Injective l := by
    apply (IsLocalization.lift_injective_iff (generated_units k q hunit)).mpr
    intro s t
    constructor
    · intro hh
      have hh' := congrArg l hh
      simpa only [l, IsLocalization.lift_eq] using hh'
    · intro hh
      rw [hk hh]
  let r (i : Fin 4) (p : R) : Localization M :=
    IsLocalization.mk' (Localization M) p (⟨q i, Submonoid.subset_closure ⟨i, rfl⟩⟩ : M)
  have lr (i : Fin 4) (p : R) : l (r i p) = k p / k (q i) :=
    lift_fraction M k (generated_units k q hunit) _ _
  have lr' (i : Fin 4) (p : R) : l' (r i p) = ev p / ev (q i) :=
    lift_fraction M ev (generated_units ev q hunit') _ _
  have hh : r 2 py ^ 2 + r 2 py * r 3 pz + r 0 pa * r 3 pz ^ 2 =
      r 1 pb - r 0 pa ^ n := by
    apply hl
    simpa only [map_add, map_sub, map_mul, map_pow, lr,
      show q 0 = qa from rfl, show q 1 = qb from rfl,
      show q 2 = qy from rfl, show q 3 = qz from rfl, ← ha, ← hb, ← hy, ← hz] using h
  have hla : S.subtype (l' (r 0 pa)) = a := by
    rw [lr', map_div₀, hkeep pa (by intro i hi; simp [T, hi]), show q 0 = qa from rfl,
      hkeep qa (by intro i hi; simp [T, hi]), ha]
  have hlb : S.subtype (l' (r 1 pb)) = b := by
    rw [lr', map_div₀, hkeep pb (by intro i hi; simp [T, hi]), show q 1 = qb from rfl,
      hkeep qb (by intro i hi; simp [T, hi]), hb]
  refine ⟨l' (r 2 py), l' (r 3 pz), (l' (r 2 py)).2, (l' (r 3 pz)).2, ?_⟩
  change S.subtype (l' (r 2 py)) ^ 2 +
    S.subtype (l' (r 2 py)) * S.subtype (l' (r 3 pz)) +
    a * S.subtype (l' (r 3 pz)) ^ 2 = b - a ^ n
  simpa only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, hla, hlb] using
    congrArg (S.subtype.comp l') hh

-- The involution reflects s, fixes b, and sends each selected z to (b - t^i) / z.
section Construction

variable (F : Type u) [Field F] (X : Type v)

abbrev Vars := Option (Option (ℕ ⊕ X))
abbrev Pol := MvPolynomial (Vars X) F
abbrev Frac := FractionRing (Pol F X)

noncomputable def bp : Pol F X := MvPolynomial.X none
noncomputable def sp : Pol F X := MvPolynomial.X (some none)
noncomputable def tp : Pol F X := sp F X * (1 - sp F X)
noncomputable def zp (i : ℕ ⊕ X) : Pol F X := MvPolynomial.X (some (some i))
noncomputable def cp (i : ℕ) : Pol F X := bp F X - tp F X ^ i

lemma cp_option (i : ℕ) :
    MvPolynomial.optionEquivLeft F (Option (ℕ ⊕ X)) (cp F X i) = Polynomial.X -
      Polynomial.C ((MvPolynomial.X none * (1 - MvPolynomial.X none)) ^ i) := by
  simp only [cp, bp, tp, sp, map_sub, map_mul, map_pow, map_one,
    MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

lemma c_nonzero (i : ℕ) : cp F X i ≠ 0 := by
  intro h
  have he := cp_option F X i
  rw [h, map_zero] at he
  exact Polynomial.X_sub_C_ne_zero _ he.symm

noncomputable def denominators (P : Set ℕ) : Submonoid (Pol F X) :=
  Submonoid.closure (Set.range (zp F X) ∪ cp F X '' P)

lemma z_mem (P : Set ℕ) (i : ℕ ⊕ X) : zp F X i ∈ denominators F X P :=
  Submonoid.subset_closure (Or.inl ⟨i, rfl⟩)

lemma c_mem (P : Set ℕ) {i : ℕ} (hi : i ∈ P) : cp F X i ∈ denominators F X P :=
  Submonoid.subset_closure (Or.inr ⟨i, hi, rfl⟩)

lemma denom_nonzero (P : Set ℕ) : denominators F X P ≤ nonZeroDivisors (Pol F X) := by
  apply Submonoid.closure_le.mpr
  rintro a (⟨j, rfl⟩ | ⟨i, _, rfl⟩)
  · exact mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero _)
  · exact mem_nonZeroDivisors_iff_ne_zero.mpr (c_nonzero F X i)

abbrev Loc (P : Set ℕ) := Localization (denominators F X P)

noncomputable def twistVars (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Vars X → Loc F X P
  | none => algebraMap _ _ (bp F X)
  | some none => 1 - algebraMap _ _ (sp F X)
  | some (some (Sum.inr x)) => algebraMap _ _ (zp F X (.inr x))
  | some (some (Sum.inl i)) =>
      if i ∈ P then IsLocalization.mk' _ (cp F X i) ⟨_, z_mem F X P (.inl i)⟩
      else algebraMap _ _ (zp F X (.inl i))

noncomputable def twistPol (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Pol F X →+* Loc F X P :=
  eval₂Hom ((algebraMap (Pol F X) (Loc F X P)).comp C) (twistVars F X P)

lemma twistPol_b (P : Set ℕ) [DecidablePred (· ∈ P)] :
    twistPol F X P (bp F X) = algebraMap _ _ (bp F X) := by
  simp [twistPol, bp, twistVars, eval₂Hom_X]

lemma twistPol_s (P : Set ℕ) [DecidablePred (· ∈ P)] :
    twistPol F X P (sp F X) = 1 - algebraMap _ _ (sp F X) := by
  simp [twistPol, sp, twistVars, eval₂Hom_X]

lemma twistPol_t (P : Set ℕ) [DecidablePred (· ∈ P)] :
    twistPol F X P (tp F X) = algebraMap _ _ (tp F X) := by
  simp only [tp, map_mul, map_one, map_sub, twistPol_s]
  ring

lemma twistPol_c (P : Set ℕ) [DecidablePred (· ∈ P)] (i : ℕ) :
    twistPol F X P (cp F X i) = algebraMap _ _ (cp F X i) := by
  simp only [cp, map_sub, map_pow, twistPol_b, twistPol_t]

lemma twistPol_z (P : Set ℕ) [DecidablePred (· ∈ P)] (i : ℕ) (hi : i ∈ P) :
    twistPol F X P (zp F X (.inl i)) * algebraMap _ _ (zp F X (.inl i)) =
      algebraMap _ _ (cp F X i) := by
  simpa [twistPol, zp, twistVars, hi] using
    IsLocalization.mk'_spec (Loc F X P) (cp F X i) ⟨_, z_mem F X P (.inl i)⟩

lemma twistPol_unit (P : Set ℕ) [DecidablePred (· ∈ P)] (a : denominators F X P) :
    IsUnit (twistPol F X P a) := by
  obtain ⟨a, ha⟩ := a
  change IsUnit (twistPol F X P a)
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases i with i | i
      · by_cases hi : i ∈ P
        · exact (IsUnit.mul_iff.mp ((twistPol_z F X P i hi).symm ▸
            IsLocalization.map_units _ ⟨_, c_mem F X P hi⟩)).1
        · simpa [twistPol, zp, twistVars, hi] using
            IsLocalization.map_units (Loc F X P) ⟨_, z_mem F X P (.inl i)⟩
      · simpa [twistPol, zp, twistVars] using
          IsLocalization.map_units (Loc F X P) ⟨_, z_mem F X P (.inr i)⟩
    · rw [twistPol_c]
      exact IsLocalization.map_units _ ⟨_, c_mem F X P hi⟩
  | one => simp
  | mul x y hx hy ihx ihy => simpa only [map_mul] using ihx.mul ihy

noncomputable def twistLoc (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Loc F X P →+* Loc F X P :=
  IsLocalization.lift (twistPol_unit F X P)

lemma twistLoc_apply (P : Set ℕ) [DecidablePred (· ∈ P)] (p : Pol F X) :
    twistLoc F X P (algebraMap _ _ p) = twistPol F X P p :=
  RingHom.congr_fun (IsLocalization.lift_comp (twistPol_unit F X P)) p

lemma twistLoc_invol (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Function.Involutive (twistLoc F X P) := by
  let f := twistLoc F X P
  have hh : f.comp f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (denominators F X P)
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, f, twistLoc_apply,
        twistPol, eval₂Hom_C]
    · intro j
      rcases j with _ | (_ | (i | x))
      · change f (f (algebraMap _ _ (bp F X))) = algebraMap _ _ (bp F X)
        simp only [f, twistLoc_apply, twistPol_b]
      · change f (f (algebraMap _ _ (sp F X))) = algebraMap _ _ (sp F X)
        simp only [f, twistLoc_apply, twistPol_s, map_sub, map_one, sub_sub_cancel]
      · change f (f (algebraMap _ _ (zp F X (.inl i)))) = algebraMap _ _ (zp F X (.inl i))
        by_cases hi : i ∈ P
        · have hz := twistPol_z F X P i hi
          let a : Loc F X P := algebraMap _ _ (zp F X (.inl i))
          have hfa : IsUnit (f a) := (IsLocalization.map_units _ ⟨_, z_mem F X P (.inl i)⟩).map f
          have hz' : f a * a = algebraMap _ _ (cp F X i) := by
            simpa only [a, f, twistLoc_apply] using hz
          apply hfa.mul_left_cancel
          calc
            f a * f (f a) = f (f a * a) := by rw [map_mul, mul_comm]
            _ = algebraMap _ _ (cp F X i) := by
              rw [hz']
              exact (twistLoc_apply F X P _).trans (twistPol_c F X P _)
            _ = f a * a := hz'.symm
        · have h : f (algebraMap _ _ (zp F X (.inl i))) = algebraMap _ _ (zp F X (.inl i)) := by
            simp [f, twistLoc_apply, twistPol, zp, eval₂Hom_X, twistVars, hi]
          rw [h, h]
      · have h : f (algebraMap _ _ (zp F X (.inr x))) = algebraMap _ _ (zp F X (.inr x)) := by
          simp [f, twistLoc_apply, twistPol, zp, eval₂Hom_X, twistVars]
        change f (f (algebraMap _ _ (zp F X (.inr x)))) = algebraMap _ _ (zp F X (.inr x))
        rw [h, h]
  exact fun a => RingHom.congr_fun hh a

lemma locEmbedUnit (P : Set ℕ) (a : denominators F X P) :
    IsUnit (algebraMap (Pol F X) (Frac F X) a) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp (denom_nonzero F X P a.2))
    ((FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)) (h.trans (map_zero _).symm))

noncomputable def locEmbed (P : Set ℕ) : Loc F X P →+* Frac F X :=
  IsLocalization.lift (locEmbedUnit F X P)

lemma locEmbed_apply (P : Set ℕ) (p : Pol F X) :
    locEmbed F X P (algebraMap _ _ p) = algebraMap _ _ p :=
  RingHom.congr_fun (IsLocalization.lift_comp (locEmbedUnit F X P)) p

lemma locEmbed_injective (P : Set ℕ) : Function.Injective (locEmbed F X P) := by
  unfold locEmbed
  apply (IsLocalization.lift_injective_iff (locEmbedUnit F X P)).mpr
  intro x y
  rw [(IsLocalization.injective _ (denom_nonzero F X P)).eq_iff,
    (FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)).eq_iff]

noncomputable def twistBase (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Pol F X →+* Frac F X :=
  (locEmbed F X P).comp ((twistLoc F X P).comp (algebraMap (Pol F X) (Loc F X P)))

set_option maxHeartbeats 600000 in
lemma twistBase_inj (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Function.Injective (twistBase F X P) := by
  intro x y h
  exact (IsLocalization.injective (Loc F X P) (denom_nonzero F X P))
    ((twistLoc_invol F X P).injective ((locEmbed_injective F X P) h))

noncomputable def twist (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Frac F X →+* Frac F X :=
  IsFractionRing.lift (twistBase_inj F X P)

lemma twist_apply (P : Set ℕ) [DecidablePred (· ∈ P)] (p : Pol F X) :
    twist F X P (algebraMap _ _ p) = locEmbed F X P (twistPol F X P p) := by
  rw [twist, IsFractionRing.lift_algebraMap]
  change locEmbed F X P (twistLoc F X P (algebraMap _ _ p)) = _
  rw [twistLoc_apply]

lemma twist_comm (P : Set ℕ) [DecidablePred (· ∈ P)] (a : Loc F X P) :
    twist F X P (locEmbed F X P a) = locEmbed F X P (twistLoc F X P a) := by
  apply RingHom.congr_fun (f := (twist F X P).comp (locEmbed F X P))
      (g := (locEmbed F X P).comp (twistLoc F X P)) _ a
  apply IsLocalization.ringHom_ext (denominators F X P)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, locEmbed_apply, twist_apply, twistLoc_apply]

lemma twist_invol (P : Set ℕ) [DecidablePred (· ∈ P)] :
    Function.Involutive (twist F X P) := by
  have hh : (twist F X P).comp (twist F X P) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Pol F X))
    apply RingHom.ext
    intro p
    change twist F X P (twist F X P (algebraMap _ _ p)) = algebraMap _ _ p
    rw [← locEmbed_apply F X P p, twist_comm, twist_comm, twistLoc_invol F X P _]
  exact fun a => RingHom.congr_fun hh a

end Construction

-- Omitting index n preserves multiplicity at the prime b - t^n.
section NormObstruction

variable (F : Type u) [Field F] (X : Type v)

open Polynomial in
lemma t_degrees : Function.Injective
    (fun n : ℕ => ((MvPolynomial.X (R := F) (none : Option (ℕ ⊕ X)) *
       (1 - MvPolynomial.X none)) ^ n)) := by
  let f : MvPolynomial (Option (ℕ ⊕ X)) F →+* Polynomial F :=
    eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  intro n m h
  have he := congrArg (fun p => (f p).natDegree) h
  have hd : (Polynomial.X * (1 - Polynomial.X) : Polynomial F).natDegree = 2 := by
    have hu : (1 - Polynomial.X : Polynomial F).natDegree = 1 := by
      rw [← neg_sub, natDegree_neg]
      simpa only [Polynomial.C_1] using (natDegree_X_sub_C (1 : F))
    rw [natDegree_mul X_ne_zero (fun hz => by simp [hz] at hu), natDegree_X, hu]
  have hf : f (MvPolynomial.X none) = Polynomial.X := by simp [f]
  simp only [map_pow, map_mul, map_one, map_sub, hf, natDegree_pow, hd] at he
  omega

lemma cp_prime (n : ℕ) : Prime (cp F X n) := by
  let e := MvPolynomial.optionEquivLeft F (Option (ℕ ⊕ X))
  apply (MulEquiv.prime_iff e).mp
  rw [show e (cp F X n) = _ from cp_option F X n]
  exact Polynomial.prime_X_sub_C _

lemma cp_avoid (P : Set ℕ) (n : ℕ) (hn : n ∉ P) (a : denominators F X P) :
    ¬ cp F X n ∣ (a : Pol F X) := by
  let hp := cp_prime F X n
  let a₀ : MvPolynomial (Option (ℕ ⊕ X)) F :=
    MvPolynomial.X none * (1 - MvPolynomial.X none)
  let e := MvPolynomial.optionEquivLeft F (Option (ℕ ⊕ X))
  let ev := (Polynomial.evalRingHom (a₀ ^ n)).comp e.toRingHom
  have hcp (m : ℕ) : ev (cp F X m) = a₀ ^ n - a₀ ^ m := by
    simp [ev, e, cp, bp, tp, sp, a₀]
  have hzp (j : ℕ ⊕ X) : ev (zp F X j) = MvPolynomial.X (some j) := by
    simp [ev, e, zp]
  obtain ⟨a, ha⟩ := a
  change ¬ cp F X n ∣ a
  induction ha using Submonoid.closure_induction with
  | one => exact hp.not_dvd_one
  | mul x y hx hy ihx ihy => exact hp.not_dvd_mul ihx ihy
  | mem q hq =>
    rintro ⟨b, hb⟩
    have hh := congrArg ev hb
    rw [map_mul, hcp, sub_self, zero_mul] at hh
    rcases hq with ⟨j, rfl⟩ | ⟨m, hm, rfl⟩
    · exact MvPolynomial.X_ne_zero _ ((hzp j).symm.trans hh)
    · rw [hcp, sub_eq_zero] at hh
      exact hn ((t_degrees F X hh).symm ▸ hm)

lemma prime_pow_cancel {R : Type u} [CommRing R] [IsDomain R]
    {p b : R} (hp : Prime p) (hb : ¬ p ∣ b) (k : ℕ) {a : R}
    (h : p ^ k ∣ a * b) : p ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨c, rfl⟩ := (hp.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) h)).resolve_right hb
    obtain ⟨d, hd⟩ := h
    have hc : c * b = p ^ k * d :=
      mul_left_cancel₀ hp.ne_zero (by simpa only [mul_assoc] using hd)
    obtain ⟨e, he⟩ := ih (a := c) ⟨d, hc⟩
    exact ⟨e, by rw [he, mul_assoc]⟩

lemma loc_pow_dvd (P : Set ℕ) (n : ℕ) (hn : n ∉ P) (a : Pol F X) (k : ℕ) :
    (algebraMap (Pol F X) (Loc F X P) (cp F X n)) ^ k ∣ algebraMap _ _ a ↔
      cp F X n ^ k ∣ a := by
  let f := algebraMap (Pol F X) (Loc F X P)
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h
    obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj (denominators F X P) b
    have he : a * (s : Pol F X) = cp F X n ^ k * c := by
      apply IsLocalization.injective (Loc F X P) (denom_nonzero F X P)
      simp only [map_mul, map_pow]
      rw [hb, mul_assoc, hs]
    exact prime_pow_cancel (cp_prime F X n) (cp_avoid F X P n hn s) k ⟨c, he⟩
  · rintro ⟨b, rfl⟩
    exact ⟨f b, by simp only [map_mul, map_pow, f]⟩

lemma loc_prime (P : Set ℕ) (n : ℕ) (hn : n ∉ P) :
    Prime (algebraMap (Pol F X) (Loc F X P) (cp F X n)) := by
  let f := algebraMap (Pol F X) (Loc F X P)
  let hp := cp_prime F X n
  have hinj := IsLocalization.injective (Loc F X P) (denom_nonzero F X P)
  have he (a : Pol F X) : f (cp F X n) ∣ f a ↔ cp F X n ∣ a := by
    simpa only [pow_one] using loc_pow_dvd F X P n hn a 1
  refine ⟨fun h => hp.ne_zero (hinj (h.trans f.map_zero.symm)), ?_, ?_⟩
  · intro h
    exact hp.not_dvd_one ((he 1).mp (by simpa only [map_one] using h.dvd))
  · intro x y h
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (denominators F X P) x
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (denominators F X P) y
    have hh : f (cp F X n) ∣ f (a * b) := by
      rw [map_mul, ← hs, ← ht, mul_mul_mul_comm]
      exact dvd_mul_of_dvd_left h _
    rcases hp.dvd_mul.mp ((he _).mp hh) with ha | hb
    · exact Or.inl ((IsLocalization.map_units (Loc F X P) s).dvd_mul_right.mp
        (hs ▸ (he _).mpr ha))
    · exact Or.inr ((IsLocalization.map_units (Loc F X P) t).dvd_mul_right.mp
        (ht ▸ (he _).mpr hb))

lemma loc_emultiplicity (P : Set ℕ) (n : ℕ) (hn : n ∉ P) (a : Pol F X) :
    emultiplicity (algebraMap (Pol F X) (Loc F X P) (cp F X n)) (algebraMap _ _ a) =
      emultiplicity (cp F X n) a := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity]
  exact loc_pow_dvd F X P n hn a k

lemma twist_order (P : Set ℕ) [DecidablePred (· ∈ P)] (n : ℕ) (a : Loc F X P) :
    emultiplicity (algebraMap (Pol F X) (Loc F X P) (cp F X n)) (twistLoc F X P a) =
      emultiplicity (algebraMap (Pol F X) (Loc F X P) (cp F X n)) a := by
  let p := algebraMap (Pol F X) (Loc F X P) (cp F X n)
  let f := twistLoc F X P
  have hf : f p = p := (twistLoc_apply F X P _).trans (twistPol_c F X P _)
  have hD (x : Loc F X P) (k : ℕ) : p ^ k ∣ x → p ^ k ∣ f x := by
    rintro ⟨q, rfl⟩
    exact ⟨f q, by rw [map_mul, map_pow, hf]⟩
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity]
  exact ⟨fun h => twistLoc_invol F X P a ▸ hD (f a) k h, hD a k⟩

lemma no_norm (P : Set ℕ) [DecidablePred (· ∈ P)] (n : ℕ) (hn : n ∉ P)
    (w : Frac F X) :
    w * twist F X P w ≠ algebraMap _ _ (cp F X n) := by
  intro h
  let f := algebraMap (Pol F X) (Loc F X P)
  let g := locEmbed F X P
  let t := twistLoc F X P
  let p := cp F X n
  letI : IsDomain (Loc F X P) := Function.Injective.isDomain g (locEmbed_injective F X P)
  have hp := loc_prime F X P n hn
  obtain ⟨a, b, hb, hw⟩ := fraction_support w
  have han : a ≠ 0 := by
    rintro rfl
    simp [hw] at h
    exact (cp_prime F X n).ne_zero ((FaithfulSMul.algebraMap_injective (Pol F X)
      (Frac F X)) (h.symm.trans (map_zero _).symm))
  have hb' : (algebraMap (Pol F X) (Frac F X)) b ≠ 0 :=
    fun h => hb ((FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)) (h.trans (map_zero _).symm))
  have hbt : twist F X P ((algebraMap (Pol F X) (Frac F X)) b) ≠ 0 :=
    fun h => hb' ((twist F X P).injective (h.trans (map_zero _).symm))
  have he : f a * t (f a) = f p * (f b * t (f b)) := by
    apply locEmbed_injective F X P
    simp only [map_mul, f, p, t, ← twist_comm, locEmbed_apply]
    rw [hw, map_div₀, div_mul_div_comm] at h
    exact (div_eq_iff (mul_ne_zero hb' hbt)).mp h
  have hm := congrArg (emultiplicity (f p)) he
  have haFin := FiniteMultiplicity.of_not_isUnit (cp_prime F X n).not_isUnit han
  have hbFin := FiniteMultiplicity.of_not_isUnit (cp_prime F X n).not_isUnit hb
  have hpFin := FiniteMultiplicity.of_not_isUnit (cp_prime F X n).not_isUnit (cp_prime F X n).ne_zero
  have hpp : multiplicity p p = 1 := multiplicity_self hpFin
  simp only [emultiplicity_mul hp, f, p, t, twist_order, loc_emultiplicity F X P n hn,
    haFin.emultiplicity_eq_multiplicity, hbFin.emultiplicity_eq_multiplicity,
    hpFin.emultiplicity_eq_multiplicity, hpp, ← ENat.natCast_add, ENat.natCast_inj] at hm
  omega

end NormObstruction

section FixedFields

variable (F : Type u) [Field F] (X : Type v)
variable (P : Set ℕ) [DecidablePred (· ∈ P)]

def fixedSubfield {K : Type w} [Field K] (f : K →+* K) : Subfield K where
  carrier := {x | f x = x}
  zero_mem' := map_zero f
  one_mem' := map_one f
  add_mem' {x y} hx hy := by
    change f (x + y) = x + y
    rw [map_add, hx, hy]
  mul_mem' {x y} hx hy := by
    change f (x * y) = x * y
    rw [map_mul, hx, hy]
  neg_mem' {x} hx := by
    change f (-x) = -x
    rw [map_neg, hx]
  inv_mem' {x} hx := by
    change f x⁻¹ = x⁻¹
    rw [map_inv₀, hx]

noncomputable def b : Frac F X := algebraMap _ _ (bp F X)
noncomputable def s : Frac F X := algebraMap _ _ (sp F X)
noncomputable def a : Frac F X := algebraMap _ _ (tp F X)
noncomputable def z (i : ℕ ⊕ X) : Frac F X := algebraMap _ _ (zp F X i)

lemma twist_b : twist F X P (b F X) = b F X := by
  rw [b, twist_apply, twistPol_b, locEmbed_apply]

lemma twist_s : twist F X P (s F X) = 1 - s F X := by
  rw [s, twist_apply, twistPol_s, map_sub, map_one, locEmbed_apply]

lemma twist_a : twist F X P (a F X) = a F X := by
  rw [a, twist_apply, twistPol_t, locEmbed_apply]

lemma twist_z (i : ℕ) (hi : i ∈ P) :
    twist F X P (z F X (.inl i)) * z F X (.inl i) = b F X - a F X ^ i := by
  have hh := congrArg (locEmbed F X P) (twistPol_z F X P i hi)
  simpa only [map_mul, locEmbed_apply, ← twist_apply, cp, map_sub, map_pow, b, a, z] using hh

lemma twist_z_right (i : X) : twist F X P (z F X (.inr i)) = z F X (.inr i) := by
  rw [z, twist_apply]
  simpa [twistPol, zp, twistVars, locEmbed_apply]

lemma s_nonfixed : s F X - (1 - s F X) ≠ 0 := by
  intro h
  have h' : sp F X - (1 - sp F X) = 0 := by
    apply FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)
    simpa only [s, map_sub, map_one, map_zero] using h
  have he := congrArg (MvPolynomial.eval fun _ : Vars X => (0 : F)) h'
  simpa [sp] using he

lemma b_powers : Function.Injective (fun n : ℕ => b F X ^ n) := by
  intro n m h
  have h' : bp F X ^ n = bp F X ^ m := by
    apply FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)
    simpa only [b, map_pow] using h
  have he := congrArg (fun p => ((MvPolynomial.optionEquivLeft F (Option (ℕ ⊕ X))) p).natDegree) h'
  simpa only [bp, map_pow, MvPolynomial.optionEquivLeft_X_none,
    Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] using he

lemma norm_exists (n : ℕ) (hn : n ∈ P) :
    ∃ y z' : fixedSubfield (twist F X P),
      (y : Frac F X) ^ 2 + y * z' + a F X * (z' : Frac F X) ^ 2 =
        b F X - a F X ^ n := by
  let f := twist F X P
  let x := z F X (.inl n)
  let d := s F X - (1 - s F X)
  let v := (x - f x) / d
  let u := x - s F X * v
  have hfd : f d = -d := by
    simp only [f, d, map_sub, map_one, twist_s]
    ring
  have hv : f v = v := by
    change f ((x - f x) / d) = (x - f x) / d
    rw [map_div₀, map_sub, show f (f x) = x from twist_invol F X P x,
      hfd, div_neg, ← neg_div, neg_sub]
  have hmul : d * v = x - f x := by
    change d * ((x - f x) / d) = x - f x
    rw [mul_comm, div_mul_cancel₀ _ (s_nonfixed F X)]
  have hu : f u = u := by
    change f (x - s F X * v) = x - s F X * v
    rw [map_sub, map_mul, hv, show f (s F X) = _ from twist_s F X P]
    dsimp only [d] at hmul
    linear_combination hmul
  have ha : a F X = s F X * (1 - s F X) := by simp only [a, tp, map_mul, map_one, map_sub, s]
  have hx : u + s F X * v = x := by dsimp only [u]; ring
  have hx' : u + (1 - s F X) * v = f x := by
    have hh := congrArg f hx
    simpa only [map_add, map_mul, hu, hv, show f (s F X) = _ from twist_s F X P] using hh
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
  change u ^ 2 + u * v + a F X * v ^ 2 = _
  calc
    _ = (u + (1 - s F X) * v) * (u + s F X * v) := by rw [ha]; ring
    _ = _ := by rw [hx, hx']; exact twist_z F X P n hn

lemma norm_absent (n : ℕ) (hn : n ∉ P) (y v : Frac F X)
    (hy : y ∈ fixedSubfield (twist F X P)) (hv : v ∈ fixedSubfield (twist F X P)) :
    y ^ 2 + y * v + a F X * v ^ 2 ≠ b F X - a F X ^ n := by
  intro h
  apply no_norm F X P n hn (y + s F X * v)
  change twist F X P y = y at hy
  change twist F X P v = v at hv
  rw [map_add, map_mul, twist_s, hy, hv]
  have ha : a F X = s F X * (1 - s F X) := by simp only [a, tp, map_mul, map_one, map_sub, s]
  rw [cp, map_sub, map_pow, ← b, ← a, ← h, ha]
  ring

lemma twist_pol_congr (Q : Set ℕ) [DecidablePred (· ∈ Q)] (p : Pol F X)
    (hp : ∀ i, (some (some (Sum.inl i)) : Vars X) ∈ p.vars → (i ∈ P ↔ i ∈ Q)) :
    twist F X P (algebraMap _ _ p) = twist F X Q (algebraMap _ _ p) := by
  classical
  have hform (J : Set ℕ) [DecidablePred (· ∈ J)] :
      (locEmbed F X J).comp (twistPol F X J) =
        eval₂Hom ((algebraMap (Pol F X) (Frac F X)).comp C)
          (fun i => locEmbed F X J (twistVars F X J i)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;>
      simp [twistPol, locEmbed_apply]
  rw [twist_apply, twist_apply]
  change ((locEmbed F X P).comp (twistPol F X P)) p =
    ((locEmbed F X Q).comp (twistPol F X Q)) p
  rw [hform P, hform Q]
  apply eval₂Hom_congr' rfl _ rfl
  intro j hj _
  rcases j with _ | (_ | (i | j))
  · simp [twistVars, locEmbed_apply, bp]
  · simp [twistVars, locEmbed_apply, sp]
  · by_cases hi : i ∈ P
    · have hq := (hp i hj).mp hi
      simp only [twistVars, if_pos hi, if_pos hq]
      have he (J : Set ℕ) :
          locEmbed F X J (IsLocalization.mk' _ (cp F X i) ⟨_, z_mem F X J (.inl i)⟩) *
            z F X (.inl i) = algebraMap _ _ (cp F X i) := by
        simpa only [z, map_mul, locEmbed_apply] using
          congrArg (locEmbed F X J)
            (IsLocalization.mk'_spec (Loc F X J) (cp F X i)
              ⟨_, z_mem F X J (.inl i)⟩)
      have hz : z F X (.inl i) ≠ 0 := by
        intro h
        exact MvPolynomial.X_ne_zero _ ((FaithfulSMul.algebraMap_injective (Pol F X)
          (Frac F X)) (h.trans (map_zero _).symm))
      exact mul_right_cancel₀ hz ((he P).trans (he Q).symm)
    · have hq : i ∉ Q := fun hq => hi ((hp i hj).mpr hq)
      simp [twistVars, hi, hq, locEmbed_apply]
  · simp [twistVars, locEmbed_apply, zp]

lemma finite_agreement (I : Type*) (T : Finset I) (k : I → Frac F X) :
    ∃ n : ℕ, ∀ i ∈ T,
      twist F X Set.univ (k i) = twist F X {j | j ≠ n} (k i) := by
  classical
  choose p q hq h using fun i => fraction_support (k i)
  let U := T.biUnion fun i => (p i).vars ∪ (q i).vars
  let idx : Vars X → ℕ
    | some (some (Sum.inl j)) => j
    | _ => 0
  obtain ⟨n, hn⟩ := Finset.exists_notMem (U.image idx)
  have hn' : (some (some (Sum.inl n)) : Vars X) ∉ U := fun h =>
    hn (Finset.mem_image.mpr ⟨_, h, rfl⟩)
  refine ⟨n, fun i hi => ?_⟩
  rw [h i, map_div₀, map_div₀]
  congr 1
  · apply twist_pol_congr
    intro j hj
    suffices j ≠ n by simp [this]
    rintro rfl
    exact hn' (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _ hj⟩)
  · apply twist_pol_congr
    intro j hj
    suffices j ≠ n by simp [this]
    rintro rfl
    exact hn' (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _ hj⟩)

set_option maxHeartbeats 500000 in
lemma fixed_not_rational (hF : (⊥ : Subfield F) = ⊤)
    (E : Subfield (Frac F X)) (hE : E = fixedSubfield (twist F X Set.univ)) :
    ¬ Nonempty (E ≃+* FractionRing (MvPolynomial X F)) := by
  classical
  rintro ⟨e⟩
  subst E
  let E := fixedSubfield (twist F X Set.univ)
  let a' : E := ⟨a F X, twist_a F X Set.univ⟩
  let b' : E := ⟨b F X, twist_b F X Set.univ⟩
  obtain ⟨T, hT⟩ := finite_specialization hF e.symm a' b'
  let k := fun i : X => (e.symm (algebraMap (MvPolynomial X F) _ (MvPolynomial.X i)) : Frac F X)
  obtain ⟨n, hn⟩ := finite_agreement F X X T k
  let S := (fixedSubfield (twist F X {j | j ≠ n})).comap E.subtype
  have hS (i : X) (hi : i ∈ T) : e.symm (algebraMap (MvPolynomial X F) _ (MvPolynomial.X i)) ∈ S := by
    change twist F X {j | j ≠ n} (k i) = k i
    exact (hn i hi).symm.trans (e.symm (algebraMap (MvPolynomial X F) _ (MvPolynomial.X i))).2
  letI : Infinite S := Infinite.of_injective (fun m : ℕ => ⟨b' ^ m, by
    change twist F X {j | j ≠ n} (b F X ^ m) = _
    simp only [map_pow, twist_b] <;> rfl⟩) (fun i j h =>
      b_powers F X (congrArg (fun p : S => ((p : E) : Frac F X)) h))
  obtain ⟨y, v, h⟩ := norm_exists F X Set.univ n (Set.mem_univ _)
  have he : y ^ 2 + y * v + a' * v ^ 2 = b' - a' ^ n := Subtype.ext h
  obtain ⟨y', v', hy', hv', hs⟩ := hT S hS n y v he
  exact norm_absent F X {j | j ≠ n} n (by simp) y' v' hy' hv'
    (congrArg E.subtype hs)

end FixedFields

end OMA.Mo98619


open OMA.Mo98619

set_option maxHeartbeats 600000 in
theorem OMA.solution : @OMA.S_mo_98619.claim := by
  classical
  intro F _ hF X hX
  haveI := OMA.Mo98619.countable_prime F hF
  haveI : Uncountable X := hX
  have hcard := rational_cardinal F X
  have hX' : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  have h₁ : (1 : Cardinal) ≤ #X := Cardinal.one_le_aleph0.trans hX'
  have hv : #(Vars X) ≤ #X := by
    rw [Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_sum]
    simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    rw [add_comm ℵ₀, Cardinal.add_eq_max hX', max_eq_left hX',
      Cardinal.add_eq_max hX', max_eq_left h₁,
      Cardinal.add_eq_max hX', max_eq_left h₁]
  obtain ⟨j⟩ : Nonempty (Vars X ↪ X) := by
    apply Cardinal.lift_mk_le.{0}.mp
    simpa only [Cardinal.lift_id] using hv
  let K := FractionRing (MvPolynomial X F)
  let m := (algebraMap (MvPolynomial X F) K).comp (MvPolynomial.rename j).toRingHom
  have hm : Function.Injective m :=
    (FaithfulSMul.algebraMap_injective _ _).comp (MvPolynomial.rename_injective j j.injective)
  let g : Frac F X →+* K := IsFractionRing.lift hm
  let E := fixedSubfield (twist F X Set.univ)
  let E' := E.map g
  let r : E →+* E' := (g.comp E.subtype).codRestrict E' (fun y =>
    Subfield.mem_map.mpr ⟨y, y.2, rfl⟩)
  let re : E ≃+* E' := RingEquiv.ofBijective r ⟨
    fun y v h => Subtype.ext (g.injective (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨v, hv, he⟩ := Subfield.mem_map.mp y.2
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩⟩
  let k : X → E := fun i => ⟨z F X (.inr i), twist_z_right F X Set.univ i⟩
  have hk : Function.Injective k := by
    intro i j h
    have hz := congrArg Subtype.val h
    have hp : zp F X (.inr i) = zp F X (.inr j) :=
      (FaithfulSMul.algebraMap_injective (Pol F X) (Frac F X)) hz
    simpa using (MvPolynomial.X_injective hp)
  have hlo : Cardinal.lift (Cardinal.mk X) ≤ Cardinal.mk ↥E' :=
    lifted_cardinal_le (re ∘ k) (re.injective.comp hk)
  refine ⟨E', le_antisymm (hcard ▸ Cardinal.mk_subtype_le _) hlo, ?_⟩
  rintro ⟨e⟩
  exact fixed_not_rational F X hF E rfl ⟨re.trans e⟩
