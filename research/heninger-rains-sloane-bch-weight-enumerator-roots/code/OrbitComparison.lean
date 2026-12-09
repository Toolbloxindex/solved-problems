import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.ModEq
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
The orbit-divisibility and weight-class comparison in the written argument.
The translation stabilizer bound, the Reed–Muller congruence and the BCH
identification are separate mathematical steps.
-/

namespace BCHWeightRoots

open scoped BigOperators

/-- If every stabilizer has order a sufficiently small power of two, the
number of points is divisible by the corresponding power of two. -/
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

/-- The two layers of an action-invariant subset are stable if membership is
preserved by translations in both directions. -/
@[instance_reducible]
def restrictAction {G X : Type*} [AddGroup G] [AddAction G X]
    (P : X → Prop) (hP : ∀ a : G, ∀ x : X, P x → P (a +ᵥ x)) :
    AddAction G {x : X // P x} where
  vadd a x := ⟨a +ᵥ x.val, hP a x.val x.property⟩
  zero_vadd x := Subtype.ext (zero_vadd G x.val)
  add_vadd a b x := Subtype.ext (add_vadd a b x.val)

/-- Weight classes of the complement have cardinalities divisible by the
required power of two if the ambient stabilizers are small there. -/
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

/-- The cardinalities of corresponding weight classes are congruent. -/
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
  let toRight : {y : Y // ¬B y.val} ≃ {x : X // A x ∧ ¬ B x ∧ weight x = w} :=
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

/-- Weighted Burnside's congruence, applied to a single weight class.
If every nonidentity translation has the same fixed-word count, this
common count is congruent to the total count modulo the group order. -/
theorem card_modEq_common_fixed_count {G X : Type*}
    [AddGroup G] [AddAction G X] [Fintype G] [Fintype X] (B : ℕ)
    (hB : ∀ a : G, a ≠ 0 → Nat.card (AddAction.fixedBy X a) = B) :
    Nat.ModEq (Fintype.card G) B (Fintype.card X) := by
  classical
  let (a : G) : Fintype (AddAction.fixedBy X a) := Fintype.ofFinite _
  let : Fintype (AddAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (G := G) (X := X)
  have h0 : Fintype.card (AddAction.fixedBy X (0 : G)) = Fintype.card X := by
    exact Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun x => ⟨x, zero_vadd G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)), h0] at h
  have he : ∑ a ∈ Finset.univ.erase (0 : G), Fintype.card (AddAction.fixedBy X a) =
      (Fintype.card G - 1) * B := by
    rw [Finset.sum_congr rfl (g := fun _ => B) (fun a ha => by
      rw [← Nat.card_eq_fintype_card]
      exact hB a (Finset.ne_of_mem_erase ha))]
    simp
  rw [he] at h
  have hG : 1 ≤ Fintype.card G :=
    Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(0 : G)⟩)
  have hsplit : (Fintype.card G - 1) * B + B = Fintype.card G * B := by
    conv_lhs => rhs; rw [← one_mul B]
    rw [← Nat.add_mul, Nat.sub_add_cancel hG]
  apply Nat.ModEq.add_left_cancel' ((Fintype.card G - 1) * B)
  rw [h, hsplit]
  simp [Nat.ModEq]

/-- A binary BCH moment, with the zeroth moment imposing overall parity. -/
def moment {F : Type*} [CommRing F] [Fintype F] (c : F → F) (j : ℕ) : F :=
  ∑ z, c z * z ^ j

/-- All the initial moments stay zero after translation. -/
theorem moments_translate {F : Type*} [CommRing F] [Fintype F]
    (c : F → F) (b : F) (J : ℕ) (hc : ∀ i ≤ J, moment c i = 0) :
    ∀ j ≤ J, moment (fun z => c (z + b)) j = 0 := by
  intro j hj
  calc
    moment (fun z => c (z + b)) j = ∑ z, c z * (z + (-b)) ^ j := by
      unfold moment
      apply Fintype.sum_equiv (Equiv.addRight b)
      intro z
      simp
    _ = ∑ i ∈ Finset.range (j + 1), moment c i * ((-b) ^ (j - i) * ↑(j.choose i)) := by
      simp only [add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      unfold moment
      simp only [Finset.sum_mul, mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hc i (hi'.trans hj), zero_mul]

#print axioms weight_classes_modEq
#print axioms card_modEq_common_fixed_count
#print axioms moments_translate

end BCHWeightRoots
