module

public import Mathlib

/-!
# Dense normal subgroups of directly indecomposable profinite groups

There is an infinite profinite group with a dense normal subgroup containing no nontrivial closed normal subgroup. Every open subgroup of the ambient group is directly indecomposable and has no nontrivial abelian normal subgroup.

Mathematical source: https://mathoverflow.net/questions/106312
-/

@[expose] public section

namespace OMA.S_mo_106312

universe u

/-- A group is directly indecomposable if each pair of complementary normal subgroups has a
trivial factor. -/
def DirectlyIndecomposable (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, (A.Normal ∧ B.Normal ∧ IsCompl A B → A = ⊥ ∨ B = ⊥)

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ (G : ProfiniteGrp.{u}) (_ : Infinite G) (N : Subgroup G),
      Dense (N : Set G) ∧ N.Normal ∧
      (∀ K : Subgroup G, (K.Normal ∧ IsClosed (K : Set G) ∧ K ≤ N → K = ⊥)) ∧
      (∀ U : OpenSubgroup G,
        DirectlyIndecomposable U ∧
        (∀ A : Subgroup U, (A.Normal ∧ IsMulCommutative A → A = ⊥)))

end OMA.S_mo_106312

theorem OMA.solution : @OMA.S_mo_106312.claim := by
  sorry
