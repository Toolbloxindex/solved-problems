module

public import HeningerRainsSloane.ReedMuller
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.FieldTheory.Finiteness

/-!
# Translation-Orbit Comparison and Theorem 2

Formalizes the translation-orbit comparison theorem for arbitrary (linear or nonlinear)
translation-invariant sets of Boolean functions containing a Reed-Muller code:
1. Orbit-stabilizer divisibility `dvd_card_of_small_stabilizers` and `weight_classes_modEq`.
2. Translation stabilizer subspace `periodSpace f` and quotient factorization:
   if `finrank (ZMod 2) (periodSpace f) ≥ m - r`, then `f ∈ reedMuller V r` (equivalently
   `f ∈ RM r m` on `Fin m → ZMod 2`).
3. **Theorem 2**: For every `0 ≤ r ≤ m` and every translation-invariant set
   `A ⊆ (V → ZMod 2)` containing `reedMuller V r`,
   `W_A(X) ≡ W_{RM(r,m)}(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})`
   and `W_A(X) ∈ P_{2^r}`.
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries
open scoped BigOperators

/-! ## Section 1: Orbit-Stabilizer Divisibility -/

/-- If a finite additive group of order `2^m` acts on a finite set `X` and every point
stabilizer has order `2^s` with `s + q ≤ m`, then `2^q ∣ |X|`. -/
theorem dvd_card_of_small_stabilizers {G X : Type*}
    [AddGroup G] [AddAction G X] [Fintype G] [Fintype X] {m q : ℕ}
    (hG : Fintype.card G = 2 ^ m)
    (hS : ∀ x : X, ∃ s : ℕ, s + q ≤ m ∧ Nat.card (AddAction.stabilizer G x) = 2 ^ s) :
    2 ^ q ∣ Fintype.card X := by
  classical
  let Ω := AddAction.orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite Ω
  let (ω : Ω) : Fintype (AddAction.orbit G ω.out) := Fintype.ofFinite _
  rw [Fintype.card_congr (AddAction.selfEquivSigmaOrbits G X), Fintype.card_sigma]
  apply Finset.dvd_sum
  intro ω _
  obtain ⟨s, hs, hc⟩ := hS ω.out
  let : Fintype (AddAction.stabilizer G ω.out) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (G := G) ω.out
  have hm : 2 ^ m = (2 ^ q * 2 ^ (m - (s + q))) * 2 ^ s := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hG, hc, hm] at h
  exact ⟨2 ^ (m - (s + q)), Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h⟩

/-- Restriction of an additive action to an action-invariant subtype. -/
@[instance_reducible]
def restrictAction {G X : Type*} [AddGroup G] [AddAction G X]
    (P : X → Prop) (hP : ∀ a : G, ∀ x : X, P x → P (a +ᵥ x)) :
    AddAction G {x : X // P x} where
  vadd a x := ⟨a +ᵥ x.val, hP a x.val x.property⟩
  zero_vadd x := Subtype.ext (zero_vadd G x.val)
  add_vadd a b x := Subtype.ext (add_vadd a b x.val)

/-- Weight classes of the complement `A \ B` have cardinalities divisible by `2^q` whenever
every element of `A \ B` has stabilizer of size `2^s` with `s + q ≤ m`. -/
theorem dvd_card_weight_class_diff {G X : Type*}
    [AddGroup G] [AddAction G X] [Fintype G] [Fintype X]
    {m q : ℕ} (hG : Fintype.card G = 2 ^ m)
    (A B : X → Prop) (weight : X → ℕ) (w : ℕ)
    (hA : ∀ a : G, ∀ x : X, A x → A (a +ᵥ x))
    (hB : ∀ a : G, ∀ x : X, B x → B (a +ᵥ x))
    (hW : ∀ a : G, ∀ x : X, weight (a +ᵥ x) = weight x)
    (hS : ∀ x, A x → ¬ B x → ∃ s : ℕ,
      s + q ≤ m ∧ Nat.card (AddAction.stabilizer G x) = 2 ^ s) :
    2 ^ q ∣ Nat.card {x : X // A x ∧ ¬ B x ∧ weight x = w} := by
  classical
  let P (x : X) := A x ∧ ¬ B x ∧ weight x = w
  have hP (a : G) (x : X) (hx : P x) : P (a +ᵥ x) := by
    refine ⟨hA a x hx.1, ?_, (hW a x).trans hx.2.2⟩
    intro hb
    apply hx.2.1
    have := hB (-a) (a +ᵥ x) hb
    simpa [← add_vadd] using this
  let : AddAction G {x : X // P x} := restrictAction P hP
  change 2 ^ q ∣ Nat.card {x : X // P x}
  rw [Nat.card_eq_fintype_card]
  apply dvd_card_of_small_stabilizers hG
  intro x
  obtain ⟨s, hs, hc⟩ := hS x.val x.property.1 x.property.2.1
  refine ⟨s, hs, ?_⟩
  have hst : AddAction.stabilizer G x = AddAction.stabilizer G x.val := by
    ext a
    simp only [AddAction.mem_stabilizer_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [hst, hc]

/-- Weight-class congruence between an invariant subset `B ⊆ A` and `A` modulo `2^q`. -/
theorem weight_classes_modEq {G X : Type*}
    [AddGroup G] [AddAction G X] [Fintype G] [Fintype X]
    {m q : ℕ} (hG : Fintype.card G = 2 ^ m)
    (A B : X → Prop) (weight : X → ℕ) (w : ℕ)
    (hBA : ∀ x, B x → A x)
    (hA : ∀ a : G, ∀ x : X, A x → A (a +ᵥ x))
    (hB : ∀ a : G, ∀ x : X, B x → B (a +ᵥ x))
    (hW : ∀ a : G, ∀ x : X, weight (a +ᵥ x) = weight x)
    (hS : ∀ x, A x → ¬ B x → ∃ s : ℕ,
      s + q ≤ m ∧ Nat.card (AddAction.stabilizer G x) = 2 ^ s) :
    Nat.ModEq (2 ^ q) (Nat.card {x : X // B x ∧ weight x = w})
      (Nat.card {x : X // A x ∧ weight x = w}) := by
  classical
  have hd := dvd_card_weight_class_diff hG A B weight w hA hB hW hS
  let Y := {x : X // A x ∧ weight x = w}
  let toLeft : {y : Y // B y.val} ≃ {x : X // B x ∧ weight x = w} :=
    { toFun := fun y => ⟨y.val.val, y.property, y.val.property.2⟩
      invFun := fun x => ⟨⟨x.val, hBA x.val x.property.1, x.property.2⟩, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let toRight : {y : Y // ¬ B y.val} ≃ {x : X // A x ∧ ¬ B x ∧ weight x = w} :=
    { toFun := fun y => ⟨y.val.val, y.val.property.1, y.property, y.val.property.2⟩
      invFun := fun x => ⟨⟨x.val, x.property.1, x.property.2.2⟩, x.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Nat.card_congr ((Equiv.sumCompl fun y : Y => B y.val).symm.trans
    (Equiv.sumCongr toLeft toRight))
  rw [Nat.card_sum] at eq
  change Nat.ModEq _ _ (Nat.card Y)
  rw [eq, Nat.modEq_iff_dvd' (Nat.le_add_right _ _)]
  simpa only [Nat.add_sub_cancel_left] using hd

/-! ## Section 2: Translation Stabilizer and Reed-Muller Membership -/

section TranslationOrbit

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Translation action of `V` on Boolean functions `V → ZMod 2`. -/
@[instance_reducible]
def translateAction : AddAction V (V → ZMod 2) where
  vadd a c := fun x => c (x + a)
  zero_vadd c := by
    funext x
    change c (x + 0) = c x
    rw [add_zero]
  add_vadd a b c := by
    funext x
    change c (x + (a + b)) = c ((x + a) + b)
    rw [add_assoc]

/-- The translation stabilizer subspace `S_f = {a ∈ V | ∀ v, f (v + a) = f v}` of a
Boolean function `f : V → ZMod 2`. -/
def periodSpace (f : V → ZMod 2) : Submodule (ZMod 2) V where
  carrier := {a | ∀ v, f (v + a) = f v}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    intro v
    change f (v + (a + b)) = f v
    rw [← add_assoc, hb (v + a), ha v]
  smul_mem' a v hv := by
    fin_cases a
    · change ∀ x, f (x + (0 : ZMod 2) • v) = f x
      simp
    · change ∀ x, f (x + (1 : ZMod 2) • v) = f x
      change ∀ x, f (x + v) = f x at hv
      simpa only [one_smul] using hv

/-- Every Boolean function `f : V → ZMod 2` factors through the quotient `V ⧸ periodSpace f`. -/
theorem factorsThrough_periodSpace (f : V → ZMod 2) :
    ∃ f' : (V ⧸ periodSpace f) → ZMod 2, ∀ v, f' ((periodSpace f).mkQ v) = f v := by
  have hf : f.FactorsThrough (periodSpace f).mkQ := by
    intro a b hab
    have h := (Submodule.Quotient.eq' (periodSpace f)).mp hab
    have eq := h a
    simpa [add_assoc] using eq.symm
  exact ⟨Function.extend (periodSpace f).mkQ f 0, hf.extend_apply _⟩

private theorem bit_affine_indicator (a b : ZMod 2) :
    a + (1 + b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

variable [Fintype V] [Module.Finite (ZMod 2) V]

/-- Any Boolean function pulled back from a quotient `V ⧸ S` of dimension at most `r`
belongs to `reedMuller V r`. -/
theorem pullback_mem_reedMuller {r : ℕ} (S : Submodule (ZMod 2) V)
    (hS : Module.finrank (ZMod 2) (V ⧸ S) ≤ r) (g : (V ⧸ S) → ZMod 2) :
    (fun x => g (S.mkQ x)) ∈ reedMuller V r := by
  classical
  let : Fintype (V ⧸ S) := Fintype.ofFinite _
  let d := Module.finrank (ZMod 2) (V ⧸ S)
  let e := (Module.finBasis (ZMod 2) (V ⧸ S)).equivFun
  let l (i : Fin d) : V →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj i).comp (e.toLinearMap.comp S.mkQ)
  let δ (z : V ⧸ S) (x : V) : ZMod 2 :=
    ∏ i, (l i x + (1 + e z i))
  have hδ (z : V ⧸ S) (x : V) : δ z x = if z = S.mkQ x then 1 else 0 := by
    by_cases hz : z = S.mkQ x
    · simp [δ, l, bit_affine_indicator, hz]
    · have hne : e (S.mkQ x) ≠ e z := fun h => hz (e.injective h).symm
      have h := not_forall.mp (mt funext hne)
      obtain ⟨i, hi⟩ := h
      rw [ite_eq_right hz]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [l, bit_affine_indicator, hi]
  have hg : (fun x => g (S.mkQ x)) = ∑ z : V ⧸ S, g z • δ z := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, hδ, smul_eq_mul]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [hg]
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨d, hS, l, fun i => 1 + e z i, rfl⟩

/-- Stabilizer-dimension criterion for Reed-Muller membership: if the translation stabilizer
`periodSpace f` has `ZMod 2`-dimension at least `m - r`, where `m = finrank (ZMod 2) V`,
then `f ∈ reedMuller V r`. -/
theorem mem_reedMuller_of_finrank_periodSpace_ge {r m : ℕ}
    (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m)
    (f : V → ZMod 2) (hdim : m - r ≤ Module.finrank (ZMod 2) (periodSpace f)) :
    f ∈ reedMuller V r := by
  have hq : Module.finrank (ZMod 2) (V ⧸ periodSpace f) ≤ r := by
    have hsum := Submodule.finrank_quotient_add_finrank (periodSpace f)
    omega
  obtain ⟨f', hf'⟩ := factorsThrough_periodSpace f
  have hpull := pullback_mem_reedMuller (periodSpace f) hq f'
  convert hpull using 1
  exact (funext hf').symm

/-- Weight-class comparison modulo `2^(r+1)` between `reedMuller V r` and any
translation-invariant set `A ⊇ reedMuller V r`. -/
theorem reedMuller_weight_classes_modEq
    (A : Set (V → ZMod 2)) (r w : ℕ)
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller V r, c ∈ A) :
    Nat.ModEq (2 ^ (r + 1))
      (Nat.card {c : V → ZMod 2 // c ∈ reedMuller V r ∧ hammingWeight c = w})
      (Nat.card {c : V → ZMod 2 // c ∈ A ∧ hammingWeight c = w}) := by
  classical
  let : AddAction V (V → ZMod 2) := translateAction
  have hcard : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  apply weight_classes_modEq hcard (· ∈ A) (· ∈ reedMuller V r) hammingWeight w
    (fun _ hx => hr _ hx) hA (fun a _ hc => reedMuller_translate a hc) hammingWeight_translate
  intro c _ hcRM
  let S := periodSpace c
  have hs : r < Module.finrank (ZMod 2) (V ⧸ S) := by
    by_contra! h
    obtain ⟨g, hg⟩ := factorsThrough_periodSpace c
    apply hcRM
    convert pullback_mem_reedMuller S h g using 1
    exact (funext hg).symm
  have hdim := Submodule.finrank_quotient_add_finrank S
  refine ⟨Module.finrank (ZMod 2) S, by omega, ?_⟩
  have e : AddAction.stabilizer V c ≃ S :=
    Equiv.subtypeEquivRight fun a => by
      rw [AddAction.mem_stabilizer_iff]
      exact funext_iff
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card]

/-! ## Section 3: Theorem 2 (Arbitrary Translation-Invariant Sets Containing `RM(r, m)`) -/

/-- **Theorem 2 (coordinate-free form):** For any `m`-dimensional `ZMod 2`-vector space `V`,
any `0 ≤ r ≤ m`, and any translation-invariant set `A ⊆ (V → ZMod 2)` containing
`reedMuller V r` (linear or nonlinear):
1. `W_A(X) ≡ W_{RM(r,m)}(X) (mod 2^{r+1})` coefficientwise,
2. `W_A(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})` coefficientwise and in `ℤ[[X]]`,
3. `W_A(X) ∈ P_{2^r}` (an exact integral `(2^r)`-th power in `1 + X ℤ[[X]]`). -/
theorem translation_invariant_congruence_and_root
    (A : Set (V → ZMod 2)) (r m : ℕ)
    (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m)
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller V r, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (reedMuller V r : Set (V → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) := by
  have h1 : ∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (reedMuller V r : Set (V → ZMod 2))) := by
    intro w
    rw [map_sub, weightSeries_coeff, weightSeries_coeff]
    have hmod := Nat.modEq_iff_dvd.mp (reedMuller_weight_classes_modEq A r w hA hr)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hmod
    exact hmod
  have h2 : ∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) := by
    intro w
    have hrm_cong := reedMuller_weightSeries_coeff_congruence (V := V) r m hm hrm w
    have hadd := dvd_add (h1 w) hrm_cong
    rw [← map_add] at hadd
    simpa only [sub_add_sub_cancel] using hadd
  have h3 : (2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r) :=
    (two_pow_dvd_iff_coeff (r + 1) _).mpr h2
  have h4 : IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) := by
    apply power_of_two_root_of_coeff_congruence r _ (1 + PowerSeries.X ^ (2 ^ (m - r)))
    · exact weightSeries_constantCoeff A (hr 0 (reedMuller V r).zero_mem)
    · simp
    · exact h2
  exact ⟨h1, h2, h3, h4⟩

end TranslationOrbit

/-- Concrete stabilizer-dimension criterion on `Fin m → ZMod 2`:
if `finrank (ZMod 2) (periodSpace f) ≥ m - r`, then `f ∈ RM r m`. -/
theorem mem_RM_of_finrank_periodSpace_ge {r m : ℕ} (hrm : r ≤ m)
    (f : (Fin m → ZMod 2) → ZMod 2)
    (hdim : m - r ≤ Module.finrank (ZMod 2) (periodSpace f)) :
    f ∈ RM r m := by
  rw [RM_eq_reedMuller]
  have hm : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    simp
  exact mem_reedMuller_of_finrank_periodSpace_ge hm hrm f hdim

/-- **Theorem 2 (concrete `RM r m` form on `Fin m → ZMod 2`):**
For any `0 ≤ r ≤ m` and any translation-invariant set `A ⊆ ((Fin m → ZMod 2) → ZMod 2)`
containing `RM r m`, `W_A(X) ≡ W_{RM(r,m)}(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})`
and `W_A(X) ∈ P_{2^r}`. -/
theorem translation_invariant_RM_congruence_and_root
    (r m : ℕ) (hrm : r ≤ m)
    (A : Set ((Fin m → ZMod 2) → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ RM r m, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) := by
  have hm : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
  have hrm_eq : (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)) =
      (reedMuller (Fin m → ZMod 2) r : Set ((Fin m → ZMod 2) → ZMod 2)) := by
    rw [RM_eq_reedMuller]
  rw [hrm_eq]
  apply translation_invariant_congruence_and_root A r m hm hrm hA
  intro c hc
  rw [← RM_eq_reedMuller] at hc
  exact hr c hc

end HeningerRainsSloane
