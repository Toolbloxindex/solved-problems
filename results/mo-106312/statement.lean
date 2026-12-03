import Mathlib

/-!
# Strange normal subgroups of profinite groups

Source: https://mathoverflow.net/questions/106312 (Colin Reid, 2012-09-04; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Can it be done with these extra conditions?” It asks for an infinite profinite
group G with a dense normal subgroup N containing no non-trivial closed normal subgroup of G,
such that every open subgroup of G is directly indecomposable and has no non-trivial abelian
normal subgroup of its own.

Conventions: Mathlib's `ProfiniteGrp` bundles a compact Hausdorff totally disconnected topological
group. The carrier universe is arbitrary, and infinitude is `Infinite`. The topology of G is used
for `Dense` and `IsClosed`. For `Subgroup`, normality is `Subgroup.Normal`, the trivial subgroup is
`⊥`, and `K ≤ N` permits equality. Mathlib's `OpenSubgroup` includes the whole group. Normality in
an open subgroup is relative to that subgroup, and abelianness is `IsMulCommutative`. Direct
indecomposability says that complementary normal subgroups, expressed using `IsCompl` in the
subgroup lattice, have a trivial factor. Abstract and topological direct decompositions agree for
compact groups with trivial center, as required of the open subgroups by the abelian condition.

Not stated here: The p-adic example, the suggested diagonal constructions, the motivating questions
on topologically simple t.d.l.c. groups, or the remarks on finitely generated profinite groups and
Nikolov–Segal.
-/

namespace OMA.S_mo_106312

universe u

/-- A group is directly indecomposable if each pair of complementary normal subgroups has a
trivial factor. -/
def DirectlyIndecomposable (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, (A.Normal ∧ B.Normal ∧ IsCompl A B → A = ⊥ ∨ B = ⊥)

theorem main :
    ∃ (G : ProfiniteGrp.{u}) (_ : Infinite G) (N : Subgroup G),
      Dense (N : Set G) ∧ N.Normal ∧
      (∀ K : Subgroup G, (K.Normal ∧ IsClosed (K : Set G) ∧ K ≤ N → K = ⊥)) ∧
      (∀ U : OpenSubgroup G,
        DirectlyIndecomposable U ∧
        (∀ A : Subgroup U, (A.Normal ∧ IsMulCommutative A → A = ⊥))) := by
  sorry

end OMA.S_mo_106312
