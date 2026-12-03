import Mathlib

/-!
# Irreducibility of a representation from its strong dual

Source: https://mathoverflow.net/questions/290399 (MathStudent, 2018-01-10; CC BY-SA).
Credit: @Toolbloxindex

For an infinite-dimensional locally convex representation $V$ of a Lie algebra over
$\mathbb{Q}_p$, the question asks whether irreducibility of the strong dual implies
irreducibility of $V$. If its dual representation $V^{\prime}$ is irreducible then, is it always true that $V$ is irreducible?

Conventions: $p$ ranges over natural primes, and Mathlib's `ℚ_[p]` is the field of
$p$-adic numbers. The Lie algebra is arbitrary, and its action is a Mathlib Lie
module action by continuous linear endomorphisms. No topology on the Lie algebra
is specified. Infinite dimension means failure of `Module.Finite`. The topology
on $V$ is Hausdorff and makes addition and scalar multiplication continuous.
Local convexity means that zero has a neighborhood basis of open
$\mathbb{Z}_p$-submodules. Mathlib's `StrongDual` consists of continuous linear
functionals with the topology of uniform convergence on bounded subsets of $V$.
The action on the strong dual is $(x \cdot f)(v)=-f(x \cdot v)$.
Irreducibility means the space is nonzero and its only closed invariant
$\mathbb{Q}_p$-linear subspaces are zero and the whole space.

Not stated here: the normable special case as a separate claim, the remarks
about dual restriction and its surjectivity, and the request for a reference on
separating a point from a closed subspace by a continuous linear functional.
-/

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

theorem main :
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
        (TopologicallyIrreducible (dualAction action) → TopologicallyIrreducible action)) := by
  sorry

end OMA.S_mo_290399
