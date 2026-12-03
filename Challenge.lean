module

public import Mathlib

/-!
# Strong dual irreducibility implies irreducibility

For the specified continuous p-adic Lie algebra action on an infinite-dimensional Hausdorff locally convex space, topological irreducibility of the dual action implies that of the original action.

Mathematical source: https://mathoverflow.net/questions/290399
-/

@[expose] public section

namespace OMA.S_mo_290399

/-- Nonarchimedean local convexity over the p-adics, expressed by open lattices at zero. -/
def IsPadicLocallyConvex {p : ℕ} [Fact (Nat.Prime p)] (V : Type*)
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V] : Prop :=
  letI : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  (nhds (0 : V)).HasBasis
    (fun W : Submodule ℤ_[p] V => IsOpen (W : Set V))
    (fun W => (W : Set V))

/-- The contragredient action on the strong dual, by negative precomposition. -/
noncomputable def dualAction {p : ℕ} [Fact (Nat.Prime p)] {𝔤 V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
    (action : 𝔤 → V →L[ℚ_[p]] V) (x : 𝔤) :
    StrongDual ℚ_[p] V →L[ℚ_[p]] StrongDual ℚ_[p] V :=
  -(action x).precomp ℚ_[p]

/-- A nonzero representation is topologically irreducible if its closed invariant
linear subspaces are precisely the zero and whole subspaces. -/
def TopologicallyIrreducible {p : ℕ} [Fact (Nat.Prime p)] {𝔤 V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
    (action : 𝔤 → V →L[ℚ_[p]] V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℚ_[p] V,
      (IsClosed (W : Set V) →
        (∀ (x : 𝔤) (v : V), (v ∈ W → action x v ∈ W)) →
        (W = ⊥ ∨ W = ⊤))

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (p : ℕ) [Fact (Nat.Prime p)]
      (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℚ_[p] 𝔤]
      (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
      [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]
      [LieRingModule 𝔤 V] [LieModule ℚ_[p] 𝔤 V]
      (hContinuous : ∀ x : 𝔤, Continuous (fun v : V => ⁅x, v⁆)),
      (¬ Module.Finite ℚ_[p] V →
        IsPadicLocallyConvex (p := p) V →
        let action : 𝔤 → V →L[ℚ_[p]] V :=
          fun x => ⟨LieModule.toEnd ℚ_[p] 𝔤 V x, hContinuous x⟩
        (TopologicallyIrreducible (dualAction action) → TopologicallyIrreducible action))

end OMA.S_mo_290399

theorem OMA.solution : @OMA.S_mo_290399.claim := by
  sorry
