module

public import Mathlib

/-!
# No surjective continuous map of the proposed homeomorphism groups

In dimension one the group of Euclidean homeomorphisms admits neither of the proposed surjective continuous homomorphisms to the indicated additive function spaces.

Mathematical source: https://mathoverflow.net/questions/346482
-/

@[expose] public section

namespace OMA.S_mo_346482

/-- Real Euclidean space with coordinates indexed by `Fin d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The compact-open topology on self-homeomorphisms, induced from continuous maps. -/
local instance homeomorphTopology (d : ℕ) :
    TopologicalSpace (Euclidean d ≃ₜ Euclidean d) :=
  TopologicalSpace.induced
    (fun h => (⟨h, h.continuous_toFun⟩ : C(Euclidean d, Euclidean d))) inferInstance

/-- Lebesgue-Bochner Lp with values in the same Euclidean space as the domain. -/
abbrev LebesgueLp (d : ℕ) (p : ENNReal) : Type :=
  MeasureTheory.Lp (Euclidean d) p
    (MeasureTheory.volume : MeasureTheory.Measure (Euclidean d))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ d : ℕ,
      (∃ p : {p : ENNReal // 1 ≤ p ∧ p < ⊤},
        letI : Fact (1 ≤ (p : ENNReal)) := ⟨p.property.1⟩
        ∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative (LebesgueLp d p.val),
          Function.Surjective f) ∨
      (∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative C(Euclidean d, Euclidean d),
        Function.Surjective f)

end OMA.S_mo_346482

theorem OMA.disproof : ¬ (@OMA.S_mo_346482.claim) := by
  sorry
