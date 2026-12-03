module

public import Mathlib

/-!
# A size bound for farthest-point cliques on convex surfaces

There is a cardinality beyond which a compact convex body with nonempty interior in three dimensions cannot have that many points that are pairwise farthest from one another in the intrinsic boundary distance.

Mathematical source: https://mathoverflow.net/questions/511494
-/

@[expose] public section

namespace OMA.S_mo_511494

/-- Intrinsic boundary distance, computed by taking the infimum of the Euclidean lengths
of continuous boundary paths between the two points. -/
noncomputable def surfaceEDist {C : Set (EuclideanSpace ℝ (Fin 3))}
    (p q : frontier C) : ENNReal :=
  sInf (Set.range fun γ : Path p q => eVariationOn (fun t : unitInterval => γ t) Set.univ)

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ k : ℕ, (4 ≤ k →
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      ∃ clique : Finset (frontier C), clique.card = k ∧
        ∀ p : frontier C, (p ∈ clique →
          ∀ q : frontier C, ((q ∈ clique ∧ q ≠ p) →
            ∀ r : frontier C, surfaceEDist p r ≤ surfaceEDist p q)))

end OMA.S_mo_511494

theorem OMA.disproof : ¬ (@OMA.S_mo_511494.claim) := by
  sorry
