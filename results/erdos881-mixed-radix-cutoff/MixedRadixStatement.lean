import Std

namespace Erdos881MixedRadix

/-- Reading a position repeatedly removes the lower mixed-radix digits. -/
def quotient (base : Nat → Nat) (start n : Nat) : Nat → Nat
  | 0 => n
  | i + 1 => quotient base (start + 1) (n / base start) i

def digit (base : Nat → Nat) (start n i : Nat) : Nat :=
  quotient base start n i % base (start + i)

def DigitProduct (base : Nat → Nat) (allowed : Nat → Nat → Prop) (x : Nat) : Prop :=
  ∀ i, allowed i (digit base 0 x i)

def ExactBasis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

def Unbounded (A : Nat → Prop) : Prop :=
  ∀ cutoff, ∃ x ≥ cutoff, A x

def rowSum {k : Nat} (f : Fin k → Nat) : Nat :=
  (List.ofFn f).sum

structure DigitColumn where
  distinguished : Nat
  entries : List Nat

def DigitColumn.capacity (c : DigitColumn) : Nat :=
  (c.entries.filter (· != c.distinguished)).length

def ColumnBudget (h : Nat) (allowed : Nat → Prop) (chosen target budget : Nat) : Prop :=
  ∀ ys : Fin h → Nat, (∀ r, allowed (ys r)) → rowSum ys = target →
    (DigitColumn.mk chosen (List.ofFn ys)).capacity ≤ budget

/-- The minimum over target digits of the maximum departure count.
    The extremum uses ordered rows, including repeated entries. -/
def LeastColumnBudget (k : Nat) (allowed : Nat → Prop) (radix chosen m : Nat) : Prop :=
  (∃ t < radix, ColumnBudget k allowed chosen t m) ∧
  ∀ w, (∃ t < radix, ColumnBudget k allowed chosen t w) → m ≤ w

/-- The maximum, over allowed distinguished digits, of the least budgets. -/
def ColumnWeight (k : Nat) (allowed : Nat → Prop) (radix w : Nat) : Prop :=
  ∃ chosen, allowed chosen ∧ LeastColumnBudget k allowed radix chosen w ∧
    ∀ a m, allowed a → LeastColumnBudget k allowed radix a m → m ≤ w

def PositionSurvivor (h : Nat) (bound : Nat → Nat)
    (allowed : Nat → Nat → Prop) (positions : List Nat) (x : Nat) : Prop :=
  DigitProduct (fun i => h * bound i + 1) allowed x ∧
  ∃ i ∈ positions, digit (fun i => h * bound i + 1) 0 x i ≠ bound i

end Erdos881MixedRadix
