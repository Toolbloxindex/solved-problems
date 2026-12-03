import Mathlib

/-!
# Paracompactness and inner product on vector bundles

Source: https://mathoverflow.net/questions/149138 (Ali Taghavi, 2013-11-17; CC BY-SA).
Credit: @Toolbloxindex

The question asks for the converse of the paracompact base theorem: "assume that $X$ is a Hausdorff space such that every
vector bundle on $X$ has a continuous inner product, does this imply that $X$ is paracompact?"

Conventions: The base is a topological space with `T2Space`, and paracompactness is
`ParacompactSpace`. Vector bundles are locally trivial finite-dimensional real vector bundles.
For each rank `n : ℕ`, including zero, `FiberBundle` and `VectorBundle` use the standard model
`EuclideanSpace ℝ (Fin n)`. The bundle quantifier ranges over arbitrary fiber families with
their real vector space structures and fiber and total space topologies, with independent Lean
universes for base and fibers. A continuous inner product is the existence of a
`Bundle.ContinuousRiemannianMetric`, a continuous section of fiberwise symmetric
positive-definite bilinear forms. Locally varying finite ranks are accounted for by the
open-and-closed rank strata.

Not stated here: the forward implication and the continuous selection questions in the comments.
-/

namespace OMA.S_mo_149138

universe u v

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
      ((∀ (n : ℕ) (E : X → Type v)
          [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
          [∀ x, TopologicalSpace (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
          Nonempty (Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n)) E)) →
        ParacompactSpace X) := by
  sorry

end OMA.S_mo_149138
