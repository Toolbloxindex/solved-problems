import OMAStatements.S_mo_356416

open scoped DirectSum BigOperators
open OMA.S_mo_356416

namespace StableBasisCounterexample

section Cyclic

variable {R : Type*} [CommRing R]

abbrev Cyclic (u : R) := ↥(Ideal.span ({u} : Set R))

def gen (u : R) : Cyclic u := ⟨u, Ideal.subset_span (by simp)⟩

lemma cyclic_surj (u : R) (a : Cyclic u) : ∃ c : R, c • gen u = a := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp a.property
  exact ⟨c, Subtype.ext (by change c * u = a.val; rw [hc, mul_comm])⟩

def Valid (u v a : R) : Prop :=
  v ∣ a ∧ ∀ z : R, z * u = 0 → z * a = 0

def evalGen {u v : R} (f : Cyclic u →ₗ[R] Cyclic v) : R :=
  (f (gen u)).val

lemma evalGen_valid {u v : R} (f : Cyclic u →ₗ[R] Cyclic v) :
    Valid u v (evalGen f) := by
  refine ⟨Ideal.mem_span_singleton.mp (f (gen u)).property, fun z hz => ?_⟩
  have h : z • gen u = 0 := Subtype.ext hz
  have he := congrArg (fun a : Cyclic u => (f a).val) h
  simp only [map_smul, map_zero] at he
  exact he

noncomputable def cyclicCoeff (u : R) (m : Cyclic u) : R :=
  (cyclic_surj u m).choose

lemma cyclicCoeff_spec (u : R) (m : Cyclic u) :
    cyclicCoeff u m • gen u = m := (cyclic_surj u m).choose_spec

lemma cyclicCoeff_mul (u : R) (m : Cyclic u) :
    cyclicCoeff u m * u = m.val :=
  congrArg Subtype.val (cyclicCoeff_spec u m)

noncomputable def ofGen {u v a : R} (h : Valid u v a) : Cyclic u →ₗ[R] Cyclic v := by
  let b : Cyclic v := ⟨a, Ideal.mem_span_singleton.mpr h.1⟩
  have he (m : Cyclic u) (c : R) (hc : c * u = m.val) :
      cyclicCoeff u m * a = c * a := by
    have hz : (cyclicCoeff u m - c) * u = 0 := by
      rw [sub_mul, cyclicCoeff_mul, hc, sub_self]
    simpa only [sub_mul, sub_eq_zero] using h.2 _ hz
  refine
    { toFun := fun m => cyclicCoeff u m • b
      map_add' := fun p q => Subtype.ext ?_
      map_smul' := fun c p => Subtype.ext ?_ }
  · change cyclicCoeff u (p + q) * a =
      cyclicCoeff u p * a + cyclicCoeff u q * a
    rw [he (p + q) (cyclicCoeff u p + cyclicCoeff u q) (by
      rw [add_mul, cyclicCoeff_mul, cyclicCoeff_mul]; rfl), add_mul]
  · change cyclicCoeff u (c • p) * a = c * (cyclicCoeff u p * a)
    rw [he (c • p) (c * cyclicCoeff u p) (by rw [mul_assoc, cyclicCoeff_mul]; rfl),
      mul_assoc]

lemma evalGen_ofGen {u v a : R} (h : Valid u v a) : evalGen (ofGen h) = a := by
  have he : (cyclicCoeff u (gen u) - 1) * u = 0 := by
    rw [sub_mul, cyclicCoeff_mul, one_mul]
    exact sub_self u
  change cyclicCoeff u (gen u) * a = a
  simpa only [sub_mul, one_mul, sub_eq_zero] using h.2 _ he

lemma hom_ext_gen {u : R} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : Cyclic u →ₗ[R] N} (h : f (gen u) = g (gen u)) : f = g := by
  ext m
  obtain ⟨c, rfl⟩ := cyclic_surj u m
  simp only [map_smul, h]

end Cyclic

section Matrix

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → R)

abbrev Summands (i : ι) := Cyclic (g i)
abbrev DS := ⨁ i, Summands g i
abbrev E := Module.End R (DS g)

abbrev inj (i : ι) := DirectSum.lof R ι (Summands g) i
abbrev proj (j : ι) := DirectSum.component R ι (Summands g) j

def entry (f : E g) (i j : ι) : R :=
  evalGen ((proj g j).comp (f.comp (inj g i)))

lemma entry_valid (f : E g) (i j : ι) : Valid (g i) (g j) (entry g f i j) :=
  evalGen_valid _

lemma entry_sub (f h : E g) (i j : ι) :
    entry g (f - h) i j = entry g f i j - entry g h i j := by
  unfold entry evalGen
  simp

lemma entry_ext {f h : E g} (he : ∀ i j, entry g f i j = entry g h i j) : f = h := by
  apply DirectSum.linearMap_ext
  intro i
  ext m j
  have hh := hom_ext_gen (f := (proj g j).comp (f.comp (inj g i)))
    (g := (proj g j).comp (h.comp (inj g i))) (Subtype.ext (he i j))
  exact congrArg (fun l : Cyclic (g i) →ₗ[R] Cyclic (g j) => (l m).val) hh

noncomputable def build (a : ι → ι → R)
    (ha : ∀ i j, Valid (g i) (g j) (a i j)) : E g :=
  DirectSum.toModule R ι (DS g) (fun i =>
    ∑ j, (inj g j).comp (ofGen (ha i j)))

lemma entry_build (a : ι → ι → R) (ha : ∀ i j, Valid (g i) (g j) (a i j))
    (i j : ι) : entry g (build g a ha) i j = a i j := by
  classical
  unfold entry evalGen build
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [DirectSum.component.of, dif_pos rfl]
    exact evalGen_ofGen (ha i j)
  · intro j' hj' hne
    simp [DirectSum.component.of, hne]
  · simp

def Factors {N : Type*} [AddCommGroup N] [Module R N] (f : Module.End R N) : Prop :=
  ∃ (d : ℕ) (s : N →ₗ[R] (Fin d → R)) (t : (Fin d → R) →ₗ[R] N), t.comp s = f

abbrev FactorIdeal (N : Type*) [AddCommGroup N] [Module R N] :=
  TwoSidedIdeal.span {f : Module.End R N | Factors f}

lemma factor_mem {N : Type*} [AddCommGroup N] [Module R N]
    (f : Module.End R N) : f ∈ FactorIdeal N ↔ Factors f := by
  constructor
  · intro hf
    induction hf using TwoSidedIdeal.span_induction with
    | mem f h => exact h
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add f h _ _ ihf ihh =>
      obtain ⟨d, s, t, rfl⟩ := ihf
      obtain ⟨d', s', t', rfl⟩ := ihh
      let e : Fin d ⊕ Fin d' ≃ Fin (d + d') := finSumFinEquiv
      let S : N →ₗ[R] (Fin (d + d') → R) := LinearMap.pi fun k =>
        Sum.elim (fun i => (LinearMap.proj i).comp s)
          (fun i => (LinearMap.proj i).comp s') (e.symm k)
      let T : (Fin (d + d') → R) →ₗ[R] N :=
        t.comp (LinearMap.pi fun i => LinearMap.proj (e (Sum.inl i))) +
        t'.comp (LinearMap.pi fun i => LinearMap.proj (e (Sum.inr i)))
      refine ⟨d + d', S, T, ?_⟩
      ext x
      have hinl : (LinearMap.pi (fun i : Fin d => LinearMap.proj (R := R)
          (e (Sum.inl i)))) (S x) = s x := by
        funext i
        simp only [LinearMap.pi_apply, LinearMap.proj_apply, S, Equiv.symm_apply_apply,
          Sum.elim_inl, LinearMap.comp_apply]
      have hinr : (LinearMap.pi (fun i : Fin d' => LinearMap.proj (R := R)
          (e (Sum.inr i)))) (S x) = s' x := by
        funext i
        simp only [LinearMap.pi_apply, LinearMap.proj_apply, S, Equiv.symm_apply_apply,
          Sum.elim_inr, LinearMap.comp_apply]
      simp only [T, LinearMap.comp_apply, LinearMap.add_apply, hinl, hinr]
    | neg f _ ih =>
      obtain ⟨d, s, t, rfl⟩ := ih
      exact ⟨d, s, -t, by ext x; simp⟩
    | left_absorb a f _ ih =>
      obtain ⟨d, s, t, rfl⟩ := ih
      exact ⟨d, s, a.comp t, rfl⟩
    | right_absorb b f _ ih =>
      obtain ⟨d, s, t, rfl⟩ := ih
      exact ⟨d, s.comp b, t, rfl⟩
  · intro hf
    exact TwoSidedIdeal.subset_span (show f ∈ {f | Factors f} from hf)

lemma factor_entry
    (hd : ∀ i (a : R), (∀ z : R, z * g i = 0 → z * a = 0) → g i ∣ a)
    (f : E g) :
    f ∈ FactorIdeal (DS g) ↔ ∀ i j, g i * g j ∣ entry g f i j := by
  classical
  constructor
  · intro hf i j
    obtain ⟨d, s, t, rfl⟩ := (factor_mem f).mp hf
    let m := inj g i (gen (g i))
    have ha (k : Fin d) : g i ∣ s m k := by
      apply hd i
      intro z hz
      have hh : z • gen (g i) = 0 := Subtype.ext hz
      have he := congrArg (fun x : Cyclic (g i) => s (inj g i x) k) hh
      simpa only [map_smul, map_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
    have hexpand : (∑ k : Fin d, (s m k) • Pi.single k (1 : R)) = s m := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    change g i * g j ∣ ((proj g j) (t (s m))).val
    rw [← hexpand, map_sum, map_sum]
    change g i * g j ∣ (Ideal.span ({g j} : Set R)).subtype
      (∑ k : Fin d, (proj g j) (t (s m k • Pi.single k 1)))
    rw [map_sum]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.sum_mem
    intro k hk
    apply Ideal.mem_span_singleton.mpr
    simp only [map_smul]
    change g i * g j ∣ s m k * ((proj g j) (t (Pi.single k 1))).val
    exact mul_dvd_mul (ha k) (Ideal.mem_span_singleton.mp
      ((proj g j) (t (Pi.single k 1))).property)
  · intro hf
    choose c hc using hf
    let e := Fintype.equivFin (ι × ι)
    let s : DS g →ₗ[R] (Fin (Fintype.card (ι × ι)) → R) :=
      LinearMap.pi fun k => (Ideal.span ({g (e.symm k).1} : Set R)).subtype.comp
        (proj g (e.symm k).1)
    let t : (Fin (Fintype.card (ι × ι)) → R) →ₗ[R] DS g :=
      ∑ k : ι × ι, (LinearMap.proj (e k)).smulRight
        (c k.1 k.2 • inj g k.2 (gen (g k.2)))
    apply (factor_mem f).mpr
    refine ⟨_, s, t, ?_⟩
    apply entry_ext g
    intro i j
    have hs (m : DS g) (k : ι × ι) : s m (e k) = ((proj g k.1) m).val := by
      change ((proj g (e.symm (e k)).1) m).val = _
      rw [e.symm_apply_apply]
    change ((proj g j) (t (s (inj g i (gen (g i)))))).val = entry g f i j
    simp only [t, LinearMap.sum_apply, map_sum, LinearMap.smulRight_apply,
      LinearMap.proj_apply, hs, map_smul]
    change (Ideal.span ({g j} : Set R)).subtype (∑ k : ι × ι, _) = entry g f i j
    rw [map_sum]
    rw [Finset.sum_eq_single (i, j)]
    · rw [DirectSum.component.of, dif_pos rfl, DirectSum.component.of, dif_pos rfl]
      change g i * (c i j * g j) = entry g f i j
      rw [hc]
      ring
    · intro k _ hne
      by_cases h₁ : k.1 = i
      · have h₂ : k.2 ≠ j := fun h₂ => hne (Prod.ext h₁ h₂)
        simp [DirectSum.component.of, h₂]
      · simp [DirectSum.component.of, Ne.symm h₁]
    · simp

lemma quotient_eq (f h : E g) :
    ((FactorIdeal (DS g)).ringCon.mk' f = (FactorIdeal (DS g)).ringCon.mk' h) ↔
      f - h ∈ FactorIdeal (DS g) := by
  rw [← sub_eq_zero, ← map_sub]
  rw [← map_zero (FactorIdeal (DS g)).ringCon.mk']
  exact (RingCon.eq _).trans (TwoSidedIdeal.mem_iff _ _).symm

end Matrix

section Code

variable {R S : Type*} [CommRing R] [CommRing S]

lemma valid_equiv (e : R ≃+* S) (u v a : R) :
    Valid (e u) (e v) (e a) ↔ Valid u v a := by
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨⟨e.symm c, e.injective (by simpa only [map_mul, RingEquiv.apply_symm_apply] using hc)⟩,
      fun z hz => e.injective ?_⟩
    simpa only [map_mul, map_zero] using h (e z) (by simp only [← map_mul, hz, map_zero])
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨⟨e c, by simpa only [map_mul] using congrArg e hc⟩, ?_⟩
    intro z hz
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [← map_mul, ← map_zero e] at hz ⊢
    exact congrArg e (h z (e.injective hz))

lemma dvd_equiv (e : R ≃+* S) (u a : R) : e u ∣ e a ↔ u ∣ a := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨e.symm c, e.injective (by simpa only [map_mul, RingEquiv.apply_symm_apply] using hc)⟩
  · rintro ⟨c, hc⟩
    exact ⟨e c, by simpa only [map_mul] using congrArg e hc⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def codeEquiv (g : ι → R) (e : R ≃+* S)
    (N : ι → ι → S →+ S)
    (hdd : ∀ i (a : S), (∀ z : S, z * e (g i) = 0 → z * a = 0) → e (g i) ∣ a)
    (hidem : ∀ i j a, N i j (N i j a) = N i j a)
    (hvalid : ∀ i j a, Valid (e (g i)) (e (g j)) (N i j a))
    (hzero : ∀ i j c, N i j (e (g i) * e (g j) * c) = 0)
    (hnorm : ∀ i j a, Valid (e (g i)) (e (g j)) a →
      e (g i) * e (g j) ∣ a - N i j a) :
    stableEnd R (DS g) ≃ ((i j : ι) → {a : S // N i j a = a}) := by
  let C := FactorIdeal (R := R) (DS g)
  have heq (f h : E g) :
      C.ringCon f h ↔ ∀ i j, N i j (e (entry g f i j)) = N i j (e (entry g h i j)) := by
    have hd (i : ι) (a : R) (ha : ∀ z : R, z * g i = 0 → z * a = 0) :
        g i ∣ a := by
      apply (dvd_equiv e _ _).mp
      apply hdd i
      intro z hz
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [← map_mul, ← map_zero e] at hz ⊢
      exact congrArg e (ha z (e.injective hz))
    rw [← RingCon.eq]
    change C.ringCon.mk' f = C.ringCon.mk' h ↔ _
    rw [quotient_eq g f h, factor_entry g hd]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [entry_sub, ← dvd_equiv e, map_mul, map_sub]
    set a := e (entry g f i j)
    set b := e (entry g h i j)
    constructor
    · rintro ⟨c, hc⟩
      have hh := congrArg (N i j) hc
      simpa only [hzero, map_sub, sub_eq_zero] using hh
    · intro hh
      have ha := hnorm i j a ((valid_equiv e _ _ _).mpr (entry_valid g f i j))
      have hb := hnorm i j b ((valid_equiv e _ _ _).mpr (entry_valid g h i j))
      have hab := dvd_sub ha hb
      rwa [show a - N i j a - (b - N i j b) = a - b by rw [hh]; abel] at hab
  let F : C.ringCon.Quotient → ((i j : ι) → {a : S // N i j a = a}) :=
    Quotient.lift (fun f i j => ⟨N i j (e (entry g f i j)), hidem i j _⟩)
      (fun f h hh => funext fun i => funext fun j => Subtype.ext ((heq f h).mp hh i j))
  change C.ringCon.Quotient ≃ _
  apply Equiv.ofBijective F
  constructor
  · intro f h
    induction f using Quotient.inductionOn with
    | h f =>
      induction h using Quotient.inductionOn with
      | h h =>
        intro hF
        apply Quotient.sound
        exact (heq f h).mpr (fun i j => congrArg (fun k => (k i j).val) hF)
  · intro a
    let v (i j : ι) : R := e.symm (a i j).val
    have hv (i j : ι) : Valid (g i) (g j) (v i j) := by
      apply (valid_equiv e _ _ _).mp
      rw [show e (v i j) = (a i j).val from e.apply_symm_apply _,
        ← (a i j).property]
      exact hvalid i j _
    refine ⟨Quotient.mk _ (build g v hv), ?_⟩
    funext i j
    apply Subtype.ext
    change N i j (e (entry g (build g v hv) i j)) = (a i j).val
    rw [entry_build]
    simpa only [v, RingEquiv.apply_symm_apply] using (a i j).property

end Code


universe u

def K := ULift.{u} (ZMod 3)

instance kField : Field K.{u} := inferInstanceAs (Field (ULift.{u} (ZMod 3)))
instance kDecidableEq : DecidableEq K.{u} := inferInstanceAs (DecidableEq (ULift.{u} (ZMod 3)))
instance kFintype : Fintype K.{u} := inferInstanceAs (Fintype (ULift.{u} (ZMod 3)))
abbrev Dual := DualNumber K
abbrev Model := DualNumber Dual

set_option synthInstance.maxHeartbeats 600000 in
instance dualRing : CommRing Dual := inferInstanceAs (CommRing (TrivSqZeroExt K K))

set_option synthInstance.maxHeartbeats 600000 in
instance modelRing : CommRing Model := inferInstanceAs (CommRing (TrivSqZeroExt Dual Dual))

instance (priority := 2000) modelHMul : HMul Model Model Model :=
  ⟨@Mul.mul _ modelRing.toMul⟩

instance (priority := 2000) modelMul : Mul Model := modelRing.toMul

set_option synthInstance.maxHeartbeats 600000 in
instance dualAlgebra : Algebra K Dual := inferInstanceAs (Algebra K (TrivSqZeroExt K K))

set_option synthInstance.maxHeartbeats 600000 in
instance modelAlgebra : Algebra K Model := inferInstanceAs (Algebra K (TrivSqZeroExt Dual Dual))

def pack (a b c d : K) : Model := ⟨⟨a, b⟩, ⟨c, d⟩⟩
def c₀ (a : Model) : K := a.fst.fst
def c₁ (a : Model) : K := a.fst.snd
def c₂ (a : Model) : K := a.snd.fst
def c₃ (a : Model) : K := a.snd.snd
def xx : Model := pack 0 1 0 0
def yy : Model := pack 0 0 1 0
def ss : Model := pack 0 0 0 1
def scalar (a : K) : Model := pack a 0 0 0

def modelProd : Model ≃ (K × K) × (K × K) where
  toFun := fun a => ((c₀ a, c₁ a), (c₂ a, c₃ a))
  invFun := fun p => pack p.1.1 p.1.2 p.2.1 p.2.2
  left_inv := fun a => by cases a with | mk a b => cases a; cases b; rfl
  right_inv := fun _ => rfl

instance : DecidableEq Model := fun a b =>
  decidable_of_iff (modelProd a = modelProd b) modelProd.injective.eq_iff

instance : Fintype Model := Fintype.ofEquiv _ modelProd.symm

lemma model_mul (a b : Model) :
    a * b = pack (c₀ a * c₀ b) (c₀ a * c₁ b + c₁ a * c₀ b)
      (c₀ a * c₂ b + c₂ a * c₀ b)
      ((c₀ a * c₃ b + c₁ a * c₂ b) + (c₂ a * c₁ b + c₃ a * c₀ b)) := rfl


lemma pack_eq_pack {a b c d e f g h : K} :
    pack a b c d = pack e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  rw [← modelProd.injective.eq_iff]
  change ((a, b), (c, d)) = ((e, f), (g, h)) ↔ _
  simp only [Prod.mk.injEq, and_assoc]

lemma pack_eta (a : Model) : pack (c₀ a) (c₁ a) (c₂ a) (c₃ a) = a :=
  modelProd.left_inv a

@[simp] lemma c_pack₀ (a b c d : K) : c₀ (pack a b c d) = a := rfl
@[simp] lemma c_pack₁ (a b c d : K) : c₁ (pack a b c d) = b := rfl
@[simp] lemma c_pack₂ (a b c d : K) : c₂ (pack a b c d) = c := rfl
@[simp] lemma c_pack₃ (a b c d : K) : c₃ (pack a b c d) = d := rfl

lemma pack_zero : (0 : Model) = pack 0 0 0 0 := rfl
lemma pack_one : (1 : Model) = pack 1 0 0 0 := rfl

lemma pack_add (a b c d e f g h : K) :
    pack a b c d + pack e f g h = pack (a+e) (b+f) (c+g) (d+h) := rfl

lemma pack_sub (a b c d e f g h : K) :
    pack a b c d - pack e f g h = pack (a-e) (b-f) (c-g) (d-h) := rfl

lemma two_mul_two_mul (d : K) : 2 * (2 * d) = d := by
  rw [← mul_assoc, show (2 : K) * 2 = 1 by decide, one_mul]

lemma add_eq_zero_k (a b : K) : a + b = 0 ↔ b = -a := by
  constructor <;> intro h <;> linear_combination h

lemma add_neg_eq_zero_k (a b : K) : a + -b = 0 ↔ b = a := by
  rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]

def vec (ch : Bool) : Fin 4 → Model :=
  ![1, xx, if ch then xx + yy else yy, ss]

def ann₁ (ch : Bool) : Fin 4 → Model := ![0, xx, if ch then xx - yy else yy, xx]
def ann₂ : Fin 4 → Model := ![0, 0, 0, yy]

def coef (_ch : Bool) (i : Fin 4) (a : Model) : Model :=
  ![a, pack (c₁ a) 0 (c₃ a) 0,
    pack (c₂ a) (c₃ a) 0 0, scalar (c₃ a)] i

def annCoef₁ (ch : Bool) (i : Fin 4) (z : Model) : Model :=
  ![0, pack (c₁ z) 0 (c₃ z) 0,
    if ch then pack (c₁ z) 0 (c₃ z) 0 else pack (c₂ z) (c₃ z) 0 0,
    pack (c₁ z) 0 (c₃ z) 0] i

def annCoef₂ (z : Model) : Model := scalar (c₂ z)

def normalFun (ch : Bool) (i j : Fin 4) (a : Model) : Model :=
  if i = 0 ∨ j = 0 then 0
  else if i = 3 ∨ j = 3 then pack 0 0 0 (c₃ a)
  else if i ≠ j then 0
  else if i = 1 then pack 0 (c₁ a) 0 (c₃ a)
  else if ch then pack 0 (c₂ a) (c₂ a) 0
  else pack 0 0 (c₂ a) (c₃ a)

def normal (ch : Bool) (i j : Fin 4) : Model →+ Model where
  toFun := normalFun ch i j
  map_zero' := by unfold normalFun; repeat' first | rfl | split
  map_add' := by
    intro a b
    unfold normalFun
    repeat' first | rfl | split

def diffCoef (ch : Bool) (i j : Fin 4) (v : Model) : Model :=
  let a := vec ch j * v
  if i = 0 then v
  else if j = 0 then coef ch i a
  else if i = 3 ∨ j = 3 then 0
  else if i ≠ j then scalar (c₃ a)
  else if i = 2 ∧ ch = true then scalar (2 * c₃ a)
  else 0

lemma annTest (ch : Bool) (i : Fin 4) :
    ann₁.{u} ch i * vec ch i = 0 ∧ ann₂.{u} i * vec ch i = 0 := by
  cases ch <;> fin_cases i <;>
    simp [vec, ann₁, ann₂, xx, yy, ss, model_mul, pack_one, pack_zero, pack_add,
      pack_sub, pack_eq_pack]

lemma annCert (ch : Bool) (i : Fin 4) :
    ∀ z : Model, z * vec ch i = 0 →
      z = ann₁ ch i * annCoef₁ ch i z + ann₂ i * annCoef₂ z := by
  intro z
  rw [← pack_eta z]
  cases ch <;> fin_cases i <;>
    simp [vec, ann₁, ann₂, annCoef₁, annCoef₂, scalar, xx, yy, ss, model_mul,
      pack_one, pack_zero, pack_add, pack_sub, pack_eq_pack, add_eq_zero_k]

lemma coefCert (ch : Bool) (i : Fin 4) :
    ∀ a : Model, ann₁ ch i * a = 0 → ann₂ i * a = 0 →
      a = vec ch i * coef ch i a := by
  intro a
  rw [← pack_eta a]
  cases ch <;> fin_cases i <;>
    simp [vec, ann₁, ann₂, coef, scalar, xx, yy, ss, model_mul, pack_one,
      pack_zero, pack_add, pack_sub, pack_eq_pack, add_neg_eq_zero_k]
  all_goals
    intro h₀ h₂ _ h₁
    exact ⟨h₀, h₁, h₂⟩

lemma modelDoubleAnn (ch : Bool) (i : Fin 4) (a : Model)
    (h : ∀ z : Model, z * vec ch i = 0 → z * a = 0) : vec ch i ∣ a :=
  ⟨coef ch i a, coefCert ch i a (h _ (annTest ch i).1) (h _ (annTest ch i).2)⟩

set_option maxHeartbeats 1000000 in
lemma normalCert (ch : Bool) (i j : Fin 4) :
    ∀ z : Model, let a := normal ch i j z
      a = vec ch j * coef ch j a ∧ ann₁ ch i * a = 0 ∧ ann₂ i * a = 0 := by
  intro z
  change let a := normalFun ch i j z
    a = vec ch j * coef ch j a ∧ ann₁ ch i * a = 0 ∧ ann₂ i * a = 0
  cases ch <;> fin_cases i <;> fin_cases j <;>
    simp [normalFun, vec, ann₁, ann₂, coef, scalar, xx, yy, ss, model_mul,
      pack_one, pack_zero, pack_add, pack_sub, pack_eq_pack]
lemma modelNormalValid (ch : Bool) (i j : Fin 4) (a : Model) :
    Valid (vec ch i) (vec ch j) (normal ch i j a) := by
  obtain ⟨h, h₁, h₂⟩ := normalCert ch i j a
  refine ⟨⟨_, h⟩, fun z hz => ?_⟩
  rw [annCert ch i z hz, add_mul, mul_right_comm (ann₁ ch i),
    mul_right_comm (ann₂ i), h₁, h₂, zero_mul, zero_mul, add_zero]

lemma modelIdem (ch : Bool) (i j : Fin 4) (a : Model) :
    normal ch i j (normal ch i j a) = normal ch i j a := by
  change normalFun ch i j (normalFun ch i j a) = normalFun ch i j a
  unfold normalFun
  repeat' first | rfl | split

set_option maxHeartbeats 1000000 in
lemma modelNormalZero (ch : Bool) (i j : Fin 4) :
    ∀ v : Model, normal ch i j (vec ch i * vec ch j * v) = 0 := by
  intro v
  change normalFun ch i j (vec ch i * vec ch j * v) = 0
  cases ch <;> fin_cases i <;> fin_cases j <;>
    simp [normalFun, vec, xx, yy, ss, model_mul,
      pack_one, pack_zero, pack_add, pack_sub, pack_eq_pack]

set_option maxHeartbeats 2000000 in
lemma diffCert (ch : Bool) (i j : Fin 4) :
    ∀ v : Model, let a := vec ch j * v
      ann₁ ch i * a = 0 → ann₂ i * a = 0 →
      a - normal ch i j a = vec ch i * vec ch j * diffCoef ch i j v := by
  intro v
  change let a := vec ch j * v
    ann₁ ch i * a = 0 → ann₂ i * a = 0 →
    a - normalFun ch i j a = vec ch i * vec ch j * diffCoef ch i j v
  cases ch <;> fin_cases i <;> fin_cases j <;>
    simp [diffCoef, normalFun, vec, ann₁, ann₂, coef, scalar, xx, yy, ss,
      model_mul, pack_one, pack_zero, pack_add, pack_sub, pack_eq_pack,
      add_neg_eq_zero_k, ← two_mul, two_mul_two_mul]
  all_goals aesop

lemma modelDiff (ch : Bool) (i j : Fin 4) (a : Model)
    (h : Valid (vec ch i) (vec ch j) a) :
    vec ch i * vec ch j ∣ a - normal ch i j a := by
  obtain ⟨⟨v, rfl⟩, h⟩ := h
  exact ⟨diffCoef ch i j v,
    diffCert ch i j v (h _ (annTest ch i).1) (h _ (annTest ch i).2)⟩

def blockSize (ch : Bool) (i j : Fin 4) : ℕ :=
  if i = 0 ∨ j = 0 then 1
  else if i = 3 ∨ j = 3 then 3
  else if i ≠ j then 1
  else if i = 1 ∨ !ch = true then 9
  else 3

def fixedEquiv {X : Type*} (f : Model → Model) (encode : X → Model) (decode : Model → X)
    (hf : ∀ a, f a = encode (decode a)) (hd : ∀ x, decode (encode x) = x) :
    {a : Model // f a = a} ≃ X where
  toFun := fun a => decode a
  invFun := fun x => ⟨encode x, by rw [hf, hd]⟩
  left_inv := fun a => Subtype.ext ((hf a).symm.trans a.property)
  right_inv := hd

lemma cardK : Fintype.card K = 3 := by
  change Fintype.card (ULift (ZMod 3)) = 3
  rw [Fintype.card_ulift, ZMod.card]

lemma fixedSocle :
    Fintype.card {a : Model // pack 0 0 0 (c₃ a) = a} = 3 :=
  (Fintype.card_congr (fixedEquiv _ (pack 0 0 0) c₃ (fun _ => rfl) (fun _ => rfl))).trans cardK

lemma fixedX :
    Fintype.card {a : Model // pack 0 (c₁ a) 0 (c₃ a) = a} = 9 := by
  rw [Fintype.card_congr (fixedEquiv _ (fun x : K × K => pack 0 x.1 0 x.2)
    (fun a => (c₁ a, c₃ a)) (fun _ => rfl) (fun _ => rfl)), Fintype.card_prod, cardK]

lemma fixedY :
    Fintype.card {a : Model // pack 0 0 (c₂ a) (c₃ a) = a} = 9 := by
  rw [Fintype.card_congr (fixedEquiv _ (fun x : K × K => pack 0 0 x.1 x.2)
    (fun a => (c₂ a, c₃ a)) (fun _ => rfl) (fun _ => rfl)), Fintype.card_prod, cardK]

lemma fixedXY :
    Fintype.card {a : Model // pack 0 (c₂ a) (c₂ a) 0 = a} = 3 :=
  (Fintype.card_congr (fixedEquiv _ (fun x : K => pack 0 x x 0) c₂
    (fun _ => rfl) (fun _ => rfl))).trans cardK

set_option maxHeartbeats 1000000 in
lemma modelBlockCard (ch : Bool) (i j : Fin 4) :
    Fintype.card {a : Model // normal ch i j a = a} = blockSize ch i j := by
  change Fintype.card {a : Model // normalFun ch i j a = a} = blockSize ch i j
  cases ch <;> fin_cases i <;> fin_cases j <;>
    simp [blockSize, normalFun, fixedSocle, fixedX, fixedY, fixedXY]

lemma modelCodeCard (ch : Bool) :
    Fintype.card ((i j : Fin 4) → {a : Model // normal ch i j a = a}) =
      if ch then 6561 else 19683 := by
  simp only [Fintype.card_pi, modelBlockCard]
  cases ch <;> decide

open scoped Pointwise

abbrev P := MvPolynomial (Fin 2) K
noncomputable def xp : P := MvPolynomial.X 0
noncomputable def yp : P := MvPolynomial.X 1
noncomputable def ideal : Ideal P := Ideal.span ({xp ^ 2, yp ^ 2} : Set P)
noncomputable def vars : Ideal P := Ideal.span (Set.range MvPolynomial.X)
abbrev A := P ⧸ ideal

noncomputable instance (priority := 2000) quotientModule : Module K A :=
  @Algebra.toModule K A _ _ inferInstance

lemma xp_mem : xp ^ 2 ∈ ideal := Ideal.subset_span (by simp)
lemma yp_mem : yp ^ 2 ∈ ideal := Ideal.subset_span (by simp)

set_option maxHeartbeats 600000 in
lemma ideal_bounds : vars.{u} ^ 3 ≤ ideal ∧ ideal.{u} ≤ vars ^ 2 := by
  constructor
  · have hs (i : Fin 2) : (MvPolynomial.X i : P.{u}) ^ 2 ∈ ideal := by
      fin_cases i
      · exact xp_mem
      · exact yp_mem
    have hm (i j k : Fin 2) :
        (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : P.{u}) ∈ ideal := by
      have hh : i = j ∨ i = k ∨ j = k := by
        simp only [Fin.ext_iff]
        omega
      rcases hh with rfl | rfl | rfl
      · rw [← pow_two, mul_comm]
        exact ideal.mul_mem_left _ (hs _)
      · rw [mul_right_comm, ← pow_two, mul_comm]
        exact ideal.mul_mem_left _ (hs _)
      · rw [mul_assoc, ← pow_two]
        exact ideal.mul_mem_left _ (hs _)
    rw [pow_succ vars 2, pow_two vars]
    unfold vars
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro p hp
    obtain ⟨q, hq, _, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hq
    exact hm i j k
  · apply Ideal.span_le.mpr
    intro p hp
    have hx : xp ∈ vars := Ideal.subset_span ⟨0, rfl⟩
    have hy : yp ∈ vars := Ideal.subset_span ⟨1, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · change xp ^ 2 ∈ vars ^ 2
      simpa only [pow_two] using (Ideal.mul_mem_mul hx hx)
    · change yp ^ 2 ∈ vars ^ 2
      simpa only [pow_two] using (Ideal.mul_mem_mul hy hy)

noncomputable abbrev qmk : P →+* A := Ideal.Quotient.mk ideal
noncomputable def xq : A := qmk xp
noncomputable def yq : A := qmk yp

lemma xq_sq : xq ^ 2 = 0 := by
  rw [xq, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr xp_mem

lemma yq_sq : yq ^ 2 = 0 := by
  rw [yq, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr yp_mem

noncomputable def eval : P →ₐ[K] Model := MvPolynomial.aeval ![xx, yy]

lemma eval_xp : eval xp = xx := MvPolynomial.aeval_X _ _
lemma eval_yp : eval yp = yy := MvPolynomial.aeval_X _ _

lemma kills_ideal : ∀ p ∈ ideal, eval p = 0 := by
  have h : ideal ≤ RingHom.ker eval := by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    change eval p = 0
    rcases hp with rfl | rfl
    · rw [map_pow, eval_xp]
      simp [pow_two, model_mul, xx, pack_zero]
    · rw [map_pow, eval_yp]
      simp [pow_two, model_mul, yy, pack_zero]
  exact fun p hp => h hp

noncomputable def quotientEval : A →ₐ[K] Model := Ideal.Quotient.liftₐ ideal eval kills_ideal

lemma eval_mk (p : P) : quotientEval (qmk p) = eval p := rfl
lemma eval_xq : quotientEval xq = xx := eval_xp
lemma eval_yq : quotientEval yq = yy := eval_yp

lemma mul_xx (a : Model) : a * xx = pack 0 (c₀ a) 0 (c₂ a) := by
  rw [model_mul]
  simp [xx]

lemma mul_yy (a : Model) : a * yy = pack 0 0 (c₀ a) (c₁ a) := by
  rw [model_mul]
  simp [yy]

lemma mul_xxyy : xx.{u} * yy = ss := by simp [model_mul, xx, yy, ss]

noncomputable def comb (a : Model) : A :=
  algebraMap K A (c₀ a) + algebraMap K A (c₁ a) * xq +
  algebraMap K A (c₂ a) * yq + algebraMap K A (c₃ a) * (xq * yq)

lemma comb_add (a b : Model) : comb (a + b) = comb a + comb b := by
  simp only [comb, c₀, c₁, c₂, c₃, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
  ring

lemma comb_scalar (k : K) : comb (algebraMap K Model k) = algebraMap K A k := by
  change algebraMap K A k + algebraMap K A 0 * xq +
    algebraMap K A 0 * yq + algebraMap K A 0 * (xq * yq) = _
  simp

lemma comb_mul_x (a : Model) : comb (a * xx) = comb a * xq := by
  rw [mul_xx]
  simp only [comb, c_pack₀, c_pack₁, c_pack₂, c_pack₃, map_zero, zero_mul, zero_add]
  linear_combination -(algebraMap K A (c₁ a) + algebraMap K A (c₃ a) * yq) * xq_sq

lemma comb_mul_y (a : Model) : comb (a * yy) = comb a * yq := by
  rw [mul_yy]
  simp only [comb, c_pack₀, c_pack₁, c_pack₂, c_pack₃, map_zero, zero_mul, add_zero]
  linear_combination -(algebraMap K A (c₂ a) + algebraMap K A (c₃ a) * xq) * yq_sq

lemma comb_eval (p : P) : comb (eval p) = qmk p := by
  induction p using MvPolynomial.induction_on with
  | C k =>
    rw [eval, MvPolynomial.aeval_C, comb_scalar] <;> rfl
  | add p q hp hq =>
    simp only [map_add, comb_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    fin_cases i
    · change comb (eval p * eval xp) = qmk p * xq
      rw [eval_xp, comb_mul_x, hp]
    · change comb (eval p * eval yp) = qmk p * yq
      rw [eval_yp, comb_mul_y, hp]

lemma eval_comb (a : Model) : quotientEval (comb a) = a := by
  simp only [comb, map_add, map_mul, AlgHom.commutes, eval_xq, eval_yq, mul_xxyy]
  change scalar (c₀ a) + scalar (c₁ a) * xx + scalar (c₂ a) * yy + scalar (c₃ a) * ss = a
  simpa [model_mul, scalar, xx, yy, ss, pack_add] using pack_eta a

noncomputable def modelEquiv : A ≃ₐ[K] Model :=
  AlgEquiv.ofBijective quotientEval
    ⟨by
      intro a b hab
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      simpa only [eval_mk, comb_eval] using congrArg comb hab,
    fun a => ⟨comb a, eval_comb a⟩⟩

lemma quotientLocal : IsLocalRing A := by
  classical
  let : Nontrivial A := ⟨⟨0, 1, fun h => zero_ne_one
    (by simpa only [map_zero, map_one] using congrArg quotientEval h)⟩⟩
  have hu (a : A) : IsUnit a ↔ c₀ (modelEquiv a) ≠ 0 := by
    have he : IsUnit a ↔ IsUnit (modelEquiv a) := by
      constructor
      · intro h
        exact h.map modelEquiv.toRingEquiv.toRingHom
      · intro h
        have h' := h.map modelEquiv.symm.toRingEquiv.toRingHom
        change IsUnit (modelEquiv.symm (modelEquiv a)) at h'
        rwa [modelEquiv.symm_apply_apply] at h'
    rw [he]
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst,
      isUnit_iff_ne_zero] <;> rfl
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a + b)
  rw [hu, not_not] at ha hb ⊢
  rw [map_add]
  change c₀ (modelEquiv a) + c₀ (modelEquiv b) = 0
  rw [ha, hb, add_zero]

def coords (ch : Bool) : Model ≃ₗ[K] Fin 4 → K where
  toFun := fun a => ![c₀ a, if ch then c₁ a - c₂ a else c₁ a, c₂ a, c₃ a]
  invFun := fun f => pack (f 0) (if ch then f 1 + f 2 else f 1) (f 2) (f 3)
  left_inv := by
    intro a
    apply modelProd.injective
    cases ch <;> simp [modelProd, pack, c₀, c₁, c₂, c₃, TrivSqZeroExt.fst, TrivSqZeroExt.snd] <;> rfl
  right_inv := by
    intro f
    funext i
    cases ch <;> fin_cases i <;> simp [pack, c₀, c₁, c₂, c₃, TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  map_add' := by
    intro a b
    funext i
    cases ch <;> fin_cases i <;> simp [c₀, c₁, c₂, c₃, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, sub_add_sub_comm]
  map_smul' := by
    intro k a
    funext i
    cases ch <;> fin_cases i <;> simp [c₀, c₁, c₂, c₃, mul_sub]

noncomputable def basis (ch : Bool) : Module.Basis (Fin 4) K A :=
  Module.Basis.ofEquivFun (modelEquiv.toLinearEquiv.trans (coords ch))

lemma model_basis (ch : Bool) (i : Fin 4) : modelEquiv (basis ch i) = vec ch i := by
  have h : (basis ch).equivFun (basis ch i) = Pi.single i 1 :=
    funext fun j => by
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      by_cases he : i = j <;> simp [he, eq_comm]
  rw [basis, Module.Basis.equivFun_ofEquivFun] at h
  change coords ch (modelEquiv (basis ch i)) = _ at h
  apply (coords ch).injective
  rw [h]
  cases ch <;> fin_cases i <;> funext j <;> fin_cases j <;>
    simp [coords, vec, xx, yy, ss, pack_one, pack_add]

noncomputable def reps (ch : Bool) : Fin 4 → P := ![1, xp, if ch then xp + yp else yp, xp * yp]

lemma basis_rep (ch : Bool) (i : Fin 4) : qmk (reps ch i) = basis ch i := by
  apply modelEquiv.injective
  rw [model_basis]
  change quotientEval (qmk _) = _
  rw [eval_mk]
  cases ch <;> fin_cases i <;> simp [reps, vec, eval_xp, eval_yp, mul_xxyy]

lemma basis_homogeneous (ch : Bool) : IsHomogeneousBasisContainingOne ideal (basis ch) := by
  refine ⟨⟨0, (basis_rep ch 0).symm.trans (map_one _)⟩, fun i => ?_⟩
  refine ⟨![0, 1, 1, 2] i, reps ch i, ?_, basis_rep ch i⟩
  have hx : xp.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hy : yp.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  cases ch <;> fin_cases i
  all_goals first
    | exact MvPolynomial.isHomogeneous_C _ 1
    | exact hx
    | exact hy
    | exact hx.add hy
    | exact hx.mul hy

def topCoeff : Model →ₗ[K] K where
  toFun := c₃
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma pairingFour :
    ∀ a : Model, c₃ (a * 1) = 0 → c₃ (a * xx) = 0 →
      c₃ (a * yy) = 0 → c₃ (a * ss) = 0 → a = 0 := by
  intro a h₃ h₂ h₁ h₀
  simp only [mul_one] at h₃
  simp only [mul_xx, c_pack₃] at h₂
  simp only [mul_yy, c_pack₃] at h₁
  have ha : c₀ a = 0 := by simpa [model_mul, ss] using h₀
  calc
    a = pack (c₀ a) (c₁ a) (c₂ a) (c₃ a) := (pack_eta a).symm
    _ = 0 := by rw [ha, h₁, h₂, h₃, pack_zero]

lemma quotientFrob :
    ∃ ℓ : A →ₗ[K] K, (LinearMap.compr₂ (LinearMap.mul K A) ℓ).Nondegenerate := by
  let ℓ := topCoeff.comp modelEquiv.toLinearEquiv.toLinearMap
  refine ⟨ℓ, ?_⟩
  have hl (a : A) (ha : ∀ b : A, ℓ (a * b) = 0) : a = 0 := by
    apply modelEquiv.injective
    rw [map_zero]
    have he (b : Model) : c₃ (modelEquiv a * b) = 0 := by
      have hh := ha (modelEquiv.symm b)
      change c₃ (modelEquiv (a * modelEquiv.symm b)) = 0 at hh
      rwa [map_mul, modelEquiv.apply_symm_apply] at hh
    exact pairingFour _ (he 1) (he xx) (he yy) (he ss)
  constructor
  · exact hl
  · intro a ha
    apply hl a
    intro b
    have hb := ha b
    change ℓ (b * a) = 0 at hb
    rwa [mul_comm b a] at hb


noncomputable def counterCodeFromModel (ch : Bool) (g : Fin 4 → A) (e : A ≃+* Model)
    (hb : ∀ i, e (g i) = vec ch i) :
    stableEnd A (DS g) ≃ ((i j : Fin 4) → {a : Model // normal ch i j a = a}) := by
  refine codeEquiv g e (normal ch) ?_ (modelIdem ch) ?_ ?_ ?_
  · intro i a
    rw [hb i]
    exact modelDoubleAnn ch i a
  · intro i j a
    rw [hb i, hb j]
    exact modelNormalValid ch i j a
  · intro i j v
    rw [hb i, hb j]
    exact modelNormalZero ch i j v
  · intro i j a
    rw [hb i, hb j]
    exact modelDiff ch i j a

set_option maxHeartbeats 350000 in
noncomputable def counterCode (ch : Bool) :
    stableEnd A (basisModule (basis ch)) ≃
      ((i j : Fin 4) → {a : Model // normal ch i j a = a}) :=
  counterCodeFromModel ch (basis ch) modelEquiv.toRingEquiv (model_basis ch)

end StableBasisCounterexample

open StableBasisCounterexample

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356416.main) := by
  intro h
  have hall := @h K _ 2 3 ideal quotientLocal
    (Module.Finite.of_basis (basis false)) ideal_bounds quotientFrob
  rw [Module.finrank_eq_card_basis (basis false), Fintype.card_fin] at hall
  obtain ⟨e⟩ := hall (basis false) (basis true)
    ⟨basis_homogeneous false, basis_homogeneous true⟩
  have hc := Fintype.card_congr ((counterCode false).symm.trans
    (e.toEquiv.trans (counterCode true)))
  have contradictionOfCards : (19683 : ℕ) = 6561 :=
    (modelCodeCard false).symm.trans (hc.trans (modelCodeCard true))
  exact (by decide : (19683 : ℕ) ≠ 6561) contradictionOfCards
