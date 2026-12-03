import Mathlib

/-!
# Compatible C¹ atlases for differentiable manifolds

Source: https://mathoverflow.net/questions/492925 (Carla_, 2025-05-20; CC BY-SA).
Credit: @Toolbloxindex

“Does every such "non-$C^1$ differentiable manifold" admit a compatible $C^1$ atlas?”
Here the given atlas has everywhere differentiable transition maps, and the question asks
for a C¹ atlas whose changes of charts with the given atlas are everywhere differentiable.

Conventions: For each dimension `n : ℕ`, the model is `EuclideanSpace ℝ (Fin n)`.
Manifolds have a Hausdorff, second-countable topology and no boundary. Atlases are
Mathlib `ChartedSpace` structures on the same topological space. Everywhere differentiable
means `DifferentiableOn ℝ` on the open source of each chart change. Both directions are
required, with no continuity assumption on the derivatives of the given or mixed changes
of charts. The new atlas satisfies `IsManifold` of order `1` for the Euclidean model
with corners.

Not stated here: The background assertion that every C¹ manifold admits a smooth
structure, the placement of the differentiable manifold category between TOP and
DIFF, and the comment that differentiable maps need not be locally Lipschitz.
-/

namespace OMA.S_mo_492925

universe u

/-- The chart change from `e` coordinates to `f` coordinates is differentiable at
every point where it is defined. -/
def DifferentiableChange {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop :=
  DifferentiableOn ℝ (e.symm.trans f) (e.symm.trans f).source

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      (A : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      ((∀ e ∈ A.atlas, ∀ f ∈ A.atlas, DifferentiableChange e f) →
        (∃ B : ChartedSpace (EuclideanSpace ℝ (Fin n)) M,
          (letI := B; IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 1 M) ∧
          (∀ e ∈ A.atlas, ∀ f ∈ B.atlas, DifferentiableChange e f ∧ DifferentiableChange f e))) := by
  sorry

end OMA.S_mo_492925
