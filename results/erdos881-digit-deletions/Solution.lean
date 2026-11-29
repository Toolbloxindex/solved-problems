import DigitalRows

namespace PalomarErdos881

def digit (b n i : Nat) : Nat := n / b ^ i % b

def Binary (b x : Nat) : Prop := ∀ i, digit b x i ≤ 1

def CylinderSurvivor (b : Nat) (positions : List Nat) (x : Nat) : Prop :=
  Binary b x ∧ ∃ i ∈ positions, digit b x i = 0

def ExactBasis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

def Unbounded (A : Nat → Prop) : Prop := ∀ cutoff, ∃ x ≥ cutoff, A x

/-- The sharp cutoff for retaining the basis after a finite digit test. -/
theorem sharp_cylinder_cutoff (b : Nat) (hb : 1 < b) (positions : List Nat)
    (hdis : positions.Nodup) :
    (b ≤ positions.length ↔ ExactBasis (CylinderSurvivor b positions) b) ∧
    (b ≤ positions.length ↔ ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat,
      xs.length ≤ b ∧ xs.sum = n ∧ ∀ x ∈ xs, CylinderSurvivor b positions x) := by
  exact DigitalDeletion.sharp_cylinder_cutoff b hb positions hdis

/-- The original-order premise and the infinite deletion for the
    full binary-digit family, at original order h ≥ 2. -/
theorem binary_family_source_case (h : Nat) (hh : 2 ≤ h) :
    (ExactBasis (Binary (h + 1)) h ∧
      ∀ D : Nat → Prop, (∀ x, D x → Binary (h + 1) x) → Unbounded D →
        ¬ ExactBasis (fun x => Binary (h + 1) x ∧ ¬ D x) h) ∧
    ∃ D : Nat → Prop, (∀ x, D x → Binary (h + 1) x) ∧ Unbounded D ∧
      ExactBasis (fun x => Binary (h + 1) x ∧ ¬ D x) (h + 1) := by
  exact DigitalDeletion.binary_family_source_case (h + 1) (by omega)

end PalomarErdos881

#print axioms PalomarErdos881.sharp_cylinder_cutoff
#print axioms PalomarErdos881.binary_family_source_case
