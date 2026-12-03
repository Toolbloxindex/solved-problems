import Mathlib

/-!
# Zipper actions of discrete groups and soficity

Source: https://mathoverflow.net/questions/61391 (Kate Juschenko, 2011-04-12; CC BY-SA).
Credit: @Toolbloxindex

Juschenko asks, “Is it true that if $\Gamma$ has zipper action then $\Gamma$ is sofic?” A zipper
action is a left action with a subset whose symmetric difference with every translate is finite
and for which the elements of the group with difference size at most any positive radius form
a finite set.

Conventions: A discrete group is represented by its underlying Mathlib `Group`. The action
uses `MulAction` on an arbitrary type, with universe levels allowing the group and the action
set to vary. Subsets and their translates use `Set` and `Set.image`. The symmetric difference
uses `symmDiff`, with finiteness expressed by `Set.Finite` and cardinality by `Set.encard`.
Radii are positive reals. An integer cardinality bound by a positive real is expressed using
its natural floor. Soficity uses finite test sets `Finset G` and positive real tolerances.
The approximating maps send the identity to the identity and take values in
`Equiv.Perm (Fin (n + 1))` for some natural `n`, ranging over all positive permutation degrees.
Mathlib's `hammingDist` counts disagreements. Its normalized value is rational and is cast
to the reals for comparison with the tolerance.

Not stated here: The comments' claim that zipper actions imply the Haagerup property and their
discussion of whether the Haagerup property implies soficity.
-/

namespace OMA.S_mo_61391

universe u v

/-- The symmetric difference of a subset with its left translate by a group element. -/
def zipperDifference {G : Type u} [Group G] {X : Type v} [MulAction G X]
    (g : G) (Z : Set X) : Set X :=
  symmDiff (Set.image (fun x => g • x) Z) Z

/-- A group admits a zipper action if some subset has finite differences and finite sublevel sets. -/
def HasZipperAction (G : Type u) [Group G] : Prop :=
  ∃ (X : Type (max u v)) (action : MulAction G X) (Z : Set X),
    letI := action
    (∀ g : G, (zipperDifference g Z).Finite) ∧
      (∀ r : ℝ, (0 < r →
        {g : G | (zipperDifference g Z).encard ≤ ↑(Nat.floor r)}.Finite))

/-- The fraction of points on which two permutations of a nonempty finite set disagree. -/
def normalizedHammingDistance {n : ℕ} (p q : Equiv.Perm (Fin (n + 1))) : ℚ :=
  (hammingDist (fun i : Fin (n + 1) => p i) (fun i : Fin (n + 1) => q i) : ℚ) /
    (n + 1 : ℚ)

/-- Soficity via normalized finite permutation approximations with almost maximal separation. -/
def IsSofic (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), (0 < ε →
    ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin (n + 1))),
      σ 1 = 1 ∧
        (∀ g h : G, (g ∈ F ∧ h ∈ F →
          (normalizedHammingDistance (σ (g * h)) (σ g * σ h) : ℝ) < ε)) ∧
        (∀ g h : G, (g ∈ F ∧ h ∈ F ∧ g ≠ h →
          1 - ε < (normalizedHammingDistance (σ g) (σ h) : ℝ))))

theorem main :
    ∀ (G : Type u) [Group G], (HasZipperAction.{u, v} G → IsSofic G) := by
  sorry

end OMA.S_mo_61391
