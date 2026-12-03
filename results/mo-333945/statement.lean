import Mathlib

/-!
# Inner fibrations induce Kan fibrations on mapping simplicial sets

Source: https://mathoverflow.net/questions/333945 (Andrea Marino, 2019-06-13; CC BY-SA).
Credit: @Toolbloxindex

“I am searching to generalize this to an arbitrary inner fibration $p:C \to D$, and show that $Map(x,y) \to Map(px,py)$ is a Kan fibration.” Here $x,y$ are any ordered pair of vertices of $C$, and the displayed map is induced by postcomposition with $p$ on cylinders with the prescribed constant ends.

Conventions: Simplicial sets are Mathlib's `SSet` in a common arbitrary universe, and a vertex is represented by a map from the standard simplex $\Delta^0$. The cylinder model uses the Mathlib internal hom $C^{\Delta^1}$. Its two restrictions have codomain $C^{\Delta^0}$, so the endpoint pullback is over the product of those two copies, using the point given by the ordered pair of constant endpoints. Endpoint indices are $0$ and $1$, in that order. The inner fibration hypothesis is `SSet.InnerFibration`, and the Kan fibration conclusion is `HomotopicalAlgebra.Fibration` for the Quillen structure on simplicial sets.

Not stated here: The comparisons with the slice mapping spaces and the preliminary claim about Kan complexes.
-/

namespace OMA.S_mo_333945

open CategoryTheory CategoryTheory.Limits
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

/-- The vertex inclusion into the standard interval with the given endpoint index. -/
def endpointInclusion (i : Fin 2) :
    (SSet.stdSimplex.obj (.mk 0) : SSet.{u}) ⟶ SSet.stdSimplex.obj (.mk 1) :=
  SSet.stdSimplex.map (SimplexCategory.δ (n := 0) i.rev)

/-- Restriction of a simplicial cylinder to its two ends, in order. -/
def endpointPair (C : SSet.{u}) :
    (ihom (SSet.stdSimplex.obj (.mk 1))).obj C ⟶
      (ihom (SSet.stdSimplex.obj (.mk 0))).obj C ⨯ (ihom (SSet.stdSimplex.obj (.mk 0))).obj C :=
  prod.lift ((MonoidalClosed.pre (endpointInclusion 0)).app C)
    ((MonoidalClosed.pre (endpointInclusion 1)).app C)

/-- The point of the endpoint internal hom specifying the constant end at a vertex. -/
def constantEndpoint {C : SSet.{u}} (x : SSet.stdSimplex.obj (.mk 0) ⟶ C) :
    SSet.stdSimplex.obj (.mk 0) ⟶ (ihom (SSet.stdSimplex.obj (.mk 0))).obj C :=
  MonoidalClosed.curry (SemiCartesianMonoidalCategory.fst _ _ ≫ x)

/-- The simplicial set of cylinders whose ends are constant at the two given vertices. -/
def mappingSpace {C : SSet.{u}} (x y : SSet.stdSimplex.obj (.mk 0) ⟶ C) : SSet.{u} :=
  pullback (endpointPair C) (prod.lift (constantEndpoint x) (constantEndpoint y))

/-- The map on the endpoint pullbacks induced by postcomposition with a simplicial map. -/
def mappingSpaceMap {C D : SSet.{u}} (p : C ⟶ D) (x y : SSet.stdSimplex.obj (.mk 0) ⟶ C) :
    mappingSpace x y ⟶ mappingSpace (x ≫ p) (y ≫ p) :=
  pullback.map _ _ _ _ ((ihom (SSet.stdSimplex.obj (.mk 1))).map p) (𝟙 _)
    (prod.map ((ihom (SSet.stdSimplex.obj (.mk 0))).map p) ((ihom (SSet.stdSimplex.obj (.mk 0))).map p))
    ((prod.lift_map _ _ _ _).trans
      ((congrArg₂ (fun f g => prod.lift f g)
        (MonoidalClosed.pre_comm_ihom_map (endpointInclusion 0) p)
        (MonoidalClosed.pre_comm_ihom_map (endpointInclusion 1) p)).trans
        (prod.comp_lift _ _ _).symm))
    ((prod.lift_map _ _ _ _).trans
      ((congrArg₂ (fun f g => prod.lift f g)
        (MonoidalClosed.curry_natural_right _ p).symm
        (MonoidalClosed.curry_natural_right _ p).symm).trans
        (Category.id_comp _).symm))

end

theorem main :
    ∀ (C D : SSet.{u}) (p : C ⟶ D),
      (SSet.InnerFibration p →
        ∀ (x y : SSet.stdSimplex.obj (.mk 0) ⟶ C),
          HomotopicalAlgebra.Fibration (mappingSpaceMap p x y)) := by
  sorry

end OMA.S_mo_333945
