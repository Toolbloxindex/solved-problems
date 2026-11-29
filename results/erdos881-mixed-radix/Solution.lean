import MixedRadixWeights

namespace PalomarErdos881MixedRadix
open Erdos881MixedRadix

theorem product_infinite_deletion (h : Nat) (hh : 2 ≤ h)
    (bound : Nat → Nat) (allowed : Nat → Nat → Prop)
    (positive : ∀ i, 0 < bound i)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (zero : ∀ i, allowed i 0) (top : ∀ i, allowed i (bound i))
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x) :
    ∃ D : Nat → Prop, (∀ x, D x → DigitProduct (fun i => h * bound i + 1) allowed x) ∧
      Unbounded D ∧ ExactBasis (fun x =>
        DigitProduct (fun i => h * bound i + 1) allowed x ∧ ¬ D x) (h + 1) := by
  exact mixed_radix_product_deletion h hh bound allowed positive allowedBound zero top cover

theorem product_minimality (h : Nat) (hh : 2 ≤ h)
    (bound : Nat → Nat) (allowed : Nat → Nat → Prop)
    (positive : ∀ i, 0 < bound i) (zero : ∀ i, allowed i 0)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x) :
    let base := fun i => h * bound i + 1
    let A := DigitProduct base allowed
    ∃ weights : Nat → Nat,
      (∀ i, ColumnWeight h (allowed i) (base i) (weights i)) ∧
      ((ExactBasis A h ∧ ∀ D : Nat → Prop, (∀ a, D a → A a) → Unbounded D →
        ¬ ExactBasis (fun x => A x ∧ ¬ D x) h) ↔
        ∀ len, rowSum (fun i : Fin len => weights i) < h) := by
  let base := fun i => h * bound i + 1
  have hb (i : Nat) : 0 < base i := Nat.zero_lt_succ _
  let weights := canonicalWeights h base allowed hb zero
  have hweight (i : Nat) : ColumnWeight h (allowed i) (base i) (weights i) :=
    canonicalWeights_spec h base allowed hb zero i
  exact ⟨weights, hweight,
    mixed_radix_product_minimal_iff h hh bound weights allowed positive zero allowedBound cover hweight⟩

end PalomarErdos881MixedRadix

#print axioms PalomarErdos881MixedRadix.product_infinite_deletion
#print axioms PalomarErdos881MixedRadix.product_minimality
