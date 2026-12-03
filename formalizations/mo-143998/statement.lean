import Mathlib

/-!
# Quotient categories and essential extension

Source: https://mathoverflow.net/questions/143998 (jason_zhou, 2013-10-05; CC BY-SA).
Credit: @Toolbloxindex

For every right Noetherian positively graded ring, the canonical projection from graded right
modules to their quotient by the torsion modules sends each essential extension to an essential
extension. The catalogue asks, “Does $\pi$ preserves essential extensions?”

Conventions: The ring is associative and unital, with an internal ℕ-grading (`GradedRing`);
right Noetherian means `IsNoetherianRing` on its opposite ring. Modules are unital right modules,
represented by `ModuleCat` over the opposite ring, with an internal ℤ-grading whose degree increases
by the degree of a homogeneous scalar. Arrows are right-linear maps of degree zero. The ring and
underlying modules are taken in a common arbitrary universe. A torsion element is annihilated
by all homogeneous scalars in degrees at or above some natural number depending on the element.
Torsion modules form the full subcategory on the modules whose elements are all torsion.
The Serre quotient and projection are Mathlib's `MorphismProperty.Localization` and
`MorphismProperty.Q` for the maps with torsion kernel and cokernel. An essential extension
is a monomorphism `f` such that `g` is monic whenever `f ≫ g` is monic.

Not stated here: The preservation of injective envelopes and the comment about torsion submodules
of injective modules being injective.
-/

open CategoryTheory

namespace OMA.S_mo_143998

universe u

variable {R : Type u} [Ring R]

/-- A right module with an internal integer grading compatible with the ring grading. -/
structure GradedRightModule (grading : ℕ → AddSubgroup R) where
  underlying : ModuleCat.{u} Rᵐᵒᵖ
  piece : ℤ → AddSubgroup underlying
  isInternal : DirectSum.IsInternal piece
  mul_mem : ∀ {i : ℕ} {j : ℤ} {r : R} {x : underlying},
    r ∈ grading i → x ∈ piece j → MulOpposite.op r • x ∈ piece (j + (i : ℤ))

variable {grading : ℕ → AddSubgroup R}

/-- The category whose arrows are the degree-preserving right-linear maps. -/
instance : Category (GradedRightModule grading) where
  Hom M N := {f : M.underlying ⟶ N.underlying //
    ∀ (j : ℤ) (x : M.underlying), x ∈ M.piece j → f x ∈ N.piece j}
  id M := ⟨𝟙 M.underlying, fun _ _ hx => hx⟩
  comp f g := ⟨f.val ≫ g.val, fun j x hx => g.property j (f.val x) (f.property j x hx)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- An element is torsion if the homogeneous pieces of sufficiently high degree annihilate it. -/
def IsTorsionElement (grading : ℕ → AddSubgroup R) {M : ModuleCat.{u} Rᵐᵒᵖ}
    (x : M) : Prop :=
  ∃ n : ℕ, ∀ (d : ℕ), n ≤ d → ∀ r : grading d, MulOpposite.op (r : R) • x = 0

/-- The object property defining the full subcategory of torsion graded right modules. -/
def torsionObjects (grading : ℕ → AddSubgroup R) :
    ObjectProperty (GradedRightModule grading) :=
  fun M => ∀ x : M.underlying, IsTorsionElement grading x

/-- Arrows with torsion kernel and cokernel, expressed on representatives in the two modules. -/
def torsionEquivalences (grading : ℕ → AddSubgroup R) :
    MorphismProperty (GradedRightModule grading) :=
  fun {M N} f =>
    (∀ x : M.underlying, (f.val x = 0 → IsTorsionElement grading x)) ∧
    (∀ y : N.underlying, ∃ n : ℕ, ∀ (d : ℕ), n ≤ d →
      ∀ r : grading d, ∃ x : M.underlying, f.val x = MulOpposite.op (r : R) • y)

/-- The Serre quotient of graded right modules by torsion, presented by localization. -/
abbrev QGr (grading : ℕ → AddSubgroup R) := (torsionEquivalences grading).Localization

/-- The canonical projection from graded right modules to their Serre quotient by torsion. -/
def projection (grading : ℕ → AddSubgroup R) :
    GradedRightModule grading ⥤ QGr grading :=
  (torsionEquivalences grading).Q

/-- A monomorphism is essential if a map out of its codomain is monic whenever the composite is. -/
def IsEssentialExtension {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f ∧ (∀ (Z : C) (g : Y ⟶ Z), (Mono (f ≫ g) → Mono g))

theorem main :
    ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
      (grading : ℕ → AddSubgroup R) [GradedRing grading]
      (M N : GradedRightModule grading) (f : M ⟶ N),
      (IsEssentialExtension f → IsEssentialExtension ((projection grading).map f)) := by sorry

end OMA.S_mo_143998
