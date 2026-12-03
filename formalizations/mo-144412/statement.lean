import Mathlib

/-!
# Aspherical presentations with finite generating sets

Source: https://mathoverflow.net/questions/144412 (Dominik Gruber, 2013-10-09; CC BY-SA).
Credit: @Toolbloxindex

“Let $G$ be a finitely generated group. Suppose $G$ has an aspherical presentation with a countably infinite generating set. Does $G$ have an aspherical presentation with a finite generating set?” Asphericity means that the universal cover of the presentation complex is contractible.

Conventions: Groups and finite generation use Mathlib's `Group` and `Group.FG`.
The generator types are small, with countable infinitude given by an equivalence with
`ℕ` and finiteness given by `Finite`, allowing zero generators. Relators are a set of
words in `FreeGroup X`, identified under free reduction. The relator set may be infinite.
The standard one-vertex presentation complex has one oriented loop per generator and
one oriented 2-cell per relator. It presents `G` when Mathlib's `PresentedGroup` is
multiplicatively isomorphic to `G`. Over `ℤ`, the lifted 2-cells are indexed by pairs of
a quotient group element and a relator, and form a `FreeAbelianGroup`. The abelianization
of the relators' normal closure is the first integral homology of the lifted 1-skeleton.
The relative homology boundary sends each lifted 2-cell to the class of its attaching
loop, represented by the relator conjugated by a chosen lift of the quotient element.
This boundary has kernel the second integral homology of the universal cover. For the
simply connected two-dimensional cover, vanishing of this homology is equivalent to
contractibility by the Hurewicz and Whitehead theorems.

Not stated here: The small-cancellation motivation and the variants for combinatorially, diagrammatically, or singularly aspherical presentations.
-/

namespace OMA.S_mo_144412

universe u

/-- The integral boundary from the lifted 2-cells to the first homology of the lifted
1-skeleton, expressed in the abelianization of the relators' normal closure. -/
noncomputable def relatorBoundary {X : Type} (R : Set (FreeGroup X)) :
    FreeAbelianGroup (PresentedGroup R × R) →+
      Additive (Abelianization (Subgroup.normalClosure R)) :=
  FreeAbelianGroup.lift fun (g, r) =>
    let w := Function.surjInv (PresentedGroup.mk_surjective R) g
    let word : FreeGroup X := r
    let wordMem : word ∈ Subgroup.normalClosure R :=
      Subgroup.subset_normalClosure r.property
    let conjugate : Subgroup.normalClosure R :=
      ⟨w * word * w⁻¹, Subgroup.normalClosure_normal.conj_mem word wordMem w⟩
    Additive.ofMul (Abelianization.of conjugate)

/-- The standard presentation complex has a contractible universal cover, expressed
by injectivity of the relative boundary in integral homology. -/
def IsAspherical {X : Type} (R : Set (FreeGroup X)) : Prop :=
  Function.Injective (relatorBoundary R)

theorem main :
    ∀ (G : Type u) [Group G],
      (Group.FG G →
        ((∃ (X : Type) (R : Set (FreeGroup X)),
            Nonempty (X ≃ ℕ) ∧ Nonempty (PresentedGroup R ≃* G) ∧ IsAspherical R) →
          ∃ (Y : Type) (S : Set (FreeGroup Y)),
            Finite Y ∧ Nonempty (PresentedGroup S ≃* G) ∧ IsAspherical S)) := by
  sorry

end OMA.S_mo_144412
