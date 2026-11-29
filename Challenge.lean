module

public import Std

@[expose] public section

/-! An exact-summand sufficient condition for the infinite-deletion question.
The proof only uses the Lean standard library. -/
namespace ProgressionDeletion

def Unbounded (S : Nat → Prop) : Prop := ∀ K, ∃ n, K ≤ n ∧ S n

def ExactSum (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

def Basis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ExactSum A k n

theorem basis_after_balanced_deletion {A B : Nat → Prop} {h a d : Nat}
    (basis : Basis A h)
    (anchor : (A a ∧ ¬B a) ∧ (A (a+d) ∧ ¬B (a+d)))
    (neighbors : ∀ x, B x → d ≤ x ∧
      (A (x-d) ∧ ¬B (x-d)) ∧ (A (x+d) ∧ ¬B (x+d))) :
    Basis (fun y => A y ∧ ¬B y) (h+1) := by sorry

theorem deletion_of_centers {A : Nat → Prop} {h d : Nat}
    (hd : 0 < d) (basis : Basis A h)
    (centers : Unbounded (fun x => d ≤ x ∧ A (x-d) ∧ A x ∧ A (x+d))) :
    ∃ B : Nat → Prop, (∀ x, B x → A x) ∧ Unbounded B ∧
      Basis (fun y => A y ∧ ¬B y) (h+1) := by sorry

end ProgressionDeletion
