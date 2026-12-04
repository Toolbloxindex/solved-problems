module

public import Mathlib

/-!
# Freeness of global sections of a sheaf with finite-rank free stalks

On a compact topological space, the global sections of a sheaf of abelian groups with finitely generated free stalks form a free abelian group.

Mathematical source: https://mathoverflow.net/questions/75275
-/

@[expose] public section

/-!
# Global sections of a sheaf with finite-rank free abelian stalks

Source: https://mathoverflow.net/questions/75275 (GMark, 2011-09-13; CC BY-SA).
Credit: @Toolbloxindex

The question concerns a sheaf $S$ of abelian groups over a compact space $X$. Suppose each stalk $S_x$ is finite rank free. Is the group of global sections free?

Conventions: Compact means `CompactSpace`, with no separation axiom. The space and the
underlying types of the abelian groups use a shared universe. The sheaf is a
`TopCat.Sheaf AddCommGrpCat`. Its stalks are given by `TopCat.Presheaf.stalk`
at every point of the space, and its global sections are the value of its
presheaf on the whole open set. All abelian groups have their canonical
`ℤ`-module structure. Finite-rank free means both `Module.Free ℤ` and
`Module.Finite ℤ`, allowing rank zero and allowing the rank to depend on the point.
Freeness of global sections means `Module.Free ℤ` with arbitrary rank.

Not stated here: The comments' separate result for the constant sheaf of integers.
-/

namespace OMA.S_mo_75275

universe u

abbrev claim : Prop :=
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
      (S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)),
      ((∀ x : X,
          Module.Free ℤ (S.presheaf.stalk x) ∧ Module.Finite ℤ (S.presheaf.stalk x)) →
        Module.Free ℤ (S.presheaf.obj (Opposite.op ⊤)))

end OMA.S_mo_75275

theorem OMA.solution : @OMA.S_mo_75275.claim := by
  sorry
