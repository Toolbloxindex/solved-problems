module

public import Mathlib

@[expose] public section

/-!
# Irreducible representations of the commutant of the bilateral shift

Source: https://mathoverflow.net/questions/275144
Credit: @dve22626-wq

Yemon Choi asks two existence questions. In the first, irreducibility concerns every
invariant linear subspace. In the second, it concerns every closed invariant linear
subspace. The representation spaces in the two questions are chosen independently.
-/

namespace OMA.S_mo_275144

noncomputable section

/-- The integers are discrete, so the bounded continuous functions are all bounded sequences. -/
abbrev BoundedSequences := BoundedContinuousFunction ℤ ℂ

/-- Precomposition with the predecessor sends a sequence `ξ` to `n ↦ ξ (n - 1)`. -/
def bilateralShift : BoundedSequences →L[ℂ] BoundedSequences :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨fun n : ℤ => n - 1, continuous_of_discreteTopology⟩

/-- The full algebra of bounded operators commuting with the shift, with its operator norm. -/
def shiftCommutant : Subalgebra ℂ (BoundedSequences →L[ℂ] BoundedSequences) :=
  Subalgebra.centralizer ℂ {bilateralShift}

/-- Existence of a representation, testing either all subspaces or only closed ones. -/
def hasIrreducibleRepresentation (closedOnly : Bool) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    ¬ FiniteDimensional ℂ X ∧
      ∃ π : shiftCommutant →ₐ[ℂ] (X →L[ℂ] X), Continuous π ∧
        ∀ V : Submodule ℂ X, (closedOnly = true → IsClosed (V : Set X)) →
          (∀ (b : shiftCommutant) (x : X), x ∈ V → π b x ∈ V) →
          V = ⊥ ∨ V = ⊤

abbrev claim : Prop :=
    hasIrreducibleRepresentation false ∧ hasIrreducibleRepresentation true

end

end OMA.S_mo_275144



/-!
# Irreducible representations of the bilateral-shift commutant

The commutant consists of all bounded complex-linear operators on the two-sided bounded sequences that commute with the shift. Both representations are unital and norm-continuous. Algebraic irreducibility quantifies over every invariant linear subspace, and topological irreducibility quantifies over closed invariant subspaces.

Mathematical source: https://mathoverflow.net/questions/275144
-/

theorem OMA.solution : @OMA.S_mo_275144.claim := by
  sorry
