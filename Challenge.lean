module

public import Mathlib

/-!
# A Monge–Ampère comparison with extended-real boundary data can fail

For convex functions on a bounded open convex domain, the stated comparison can fail when the lower envelopes at the boundary can be infinite. The counterexample uses a convex barrier that diverges at the boundary and its translate by a constant.

Mathematical source: https://mathoverflow.net/questions/500073
-/

@[expose] public section

namespace OMA.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {n : ℕ}

/-- The extended-real lower limit obtained by approaching a point through the domain. -/
noncomputable def lowerEnvelope (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.liminf (fun y => (u y : EReal)) (𝓝[Ω] x)

/-- The Lebesgue volume of the subgradients at points in the indicated subset of the domain. -/
noncomputable def mongeAmpereMass (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume {p : EuclideanSpace ℝ (Fin n) |
    ∃ x ∈ s ∩ Ω, ∀ y ∈ Ω, u x + inner ℝ p (y - x) ≤ u y}

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n) → ℝ),
      (IsOpen Ω → Bornology.IsBounded Ω → ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        (∀ x ∈ frontier Ω, lowerEnvelope Ω u x ≤ lowerEnvelope Ω v x) →
        (∀ s : Set (EuclideanSpace ℝ (Fin n)), (MeasurableSet s → s ⊆ Ω →
          mongeAmpereMass Ω v s ≤ mongeAmpereMass Ω u s)) →
        (∀ x ∈ Ω, u x ≤ v x))

end OMA.S_mo_500073

theorem OMA.disproof : ¬ (@OMA.S_mo_500073.claim) := by
  sorry
