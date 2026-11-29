import MixedRadixCutoff

namespace PalomarErdos881MixedRadixCutoff
open Erdos881MixedRadix

theorem sharp_maximal_cylinder_cutoff (h : Nat) (hh : 2 ≤ h)
    (bound : Nat → Nat) (allowed : Nat → Nat → Prop) (positions : List Nat)
    (distinct : positions.Nodup) (positive : ∀ i, 0 < bound i)
    (zero : ∀ i, allowed i 0) (top : ∀ i, allowed i (bound i))
    (boundAlphabet : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x) :
    let base := fun i => h * bound i + 1
    Unbounded (fun x => DigitProduct base allowed x ∧
      ∀ i ∈ positions, digit base 0 x i = bound i) ∧
    ∃ q : Nat → Nat,
      (∀ i, LeastColumnBudget (h + 1) (allowed i) (base i) (bound i) (q i)) ∧
      ((h + 1 ≤ (positions.map q).sum) ↔
        ExactBasis (PositionSurvivor h bound allowed positions) (h + 1)) ∧
      ((h + 1 ≤ (positions.map q).sum) ↔
        ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length ≤ h + 1 ∧ xs.sum = n ∧
          ∀ x ∈ xs, 0 < x ∧ PositionSurvivor h bound allowed positions x) := by
  exact Erdos881MixedRadix.sharp_maximal_cylinder_cutoff h hh bound allowed positions
    distinct positive zero top boundAlphabet cover

end PalomarErdos881MixedRadixCutoff

#print axioms PalomarErdos881MixedRadixCutoff.sharp_maximal_cylinder_cutoff
