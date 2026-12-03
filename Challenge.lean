module

public import Mathlib

/-!
# A rigid inclusion of atomless complete Boolean algebras

There are two atomless complete Boolean algebras with nontrivial automorphisms and a proper complete embedding for which only the identity on the larger algebra fixes the image pointwise.

Mathematical source: https://mathoverflow.net/questions/386516
-/

@[expose] public section

namespace OMA.S_mo_386516

universe u

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ (A B : Type u) (_ : CompleteBooleanAlgebra A) (_ : CompleteBooleanAlgebra B)
      (i : CompleteLatticeHom A B),
      Function.Injective i ∧
      ¬ Function.Surjective i ∧
      (∀ φ : B ≃o B, ((∀ a : A, φ (i a) = i a) → φ = OrderIso.refl B)) ∧
      (∃ φ : A ≃o A, φ ≠ OrderIso.refl A) ∧
      (∃ φ : B ≃o B, φ ≠ OrderIso.refl B) ∧
      (∀ a : A, ¬ IsAtom a) ∧
      (∀ b : B, ¬ IsAtom b)

end OMA.S_mo_386516

theorem OMA.solution : @OMA.S_mo_386516.claim := by
  sorry
