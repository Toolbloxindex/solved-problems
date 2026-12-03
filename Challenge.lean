module

public import Mathlib

/-!
# Bundle metrics do not force paracompactness

A Hausdorff space can admit continuous inner products on every finite-rank real vector bundle and still fail to be paracompact.

Mathematical source: https://mathoverflow.net/questions/149138
-/

@[expose] public section

namespace OMA.S_mo_149138

universe u v

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
      ((∀ (n : ℕ) (E : X → Type v)
          [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
          [∀ x, TopologicalSpace (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
          Nonempty (Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n)) E)) →
        ParacompactSpace X)

end OMA.S_mo_149138

theorem OMA.disproof : ¬ (@OMA.S_mo_149138.claim) := by
  sorry
