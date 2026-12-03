module

public import Mathlib

/-!
# A finite generation bound for graph automorphism invariants

For every vertex count there is a uniform finite bound on the degrees needed to generate the complex polynomial invariant ring of a simple graph under its automorphism action.

Mathematical source: https://mathoverflow.net/questions/433948
-/

@[expose] public section

namespace OMA.S_mo_433948

/-- The complex polynomial subalgebra fixed by all automorphisms of the graph. -/
noncomputable def invariantSubalgebra {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  ⨅ σ : SimpleGraph.Iso G G,
    AlgHom.equalizer (MvPolynomial.rename (fun i => σ i))
      (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ n : ℕ, ∃ d : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ generators : Finset (MvPolynomial (Fin n) ℂ),
        (∀ p ∈ generators, p.totalDegree ≤ d) ∧
          Algebra.adjoin ℂ (generators : Set (MvPolynomial (Fin n) ℂ)) =
            invariantSubalgebra G

end OMA.S_mo_433948

theorem OMA.solution : @OMA.S_mo_433948.claim := by
  sorry
