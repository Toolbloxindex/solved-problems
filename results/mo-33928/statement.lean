import Mathlib

/-!
# Connected inner limiting sets

Source: https://mathoverflow.net/questions/33928 (Garabed Gulbenkian, 2010-07-30; CC BY-SA).
Credit: @Toolbloxindex

The ambient space is a finite-dimensional Euclidean space or an infinite-dimensional separable
Banach space. An inner limiting set is a countable intersection of ambient open sets.
Does every infinite connected inner limiting subset of M
contain an infinite connected proper subset H and a point p that is not a limit point of H?

Conventions: The ambient space is a normed real vector space with its norm topology. The
Euclidean alternative uses a linear isometry equivalence with `EuclideanSpace ℝ (Fin n)` for
a natural number `n`, including zero. The Banach alternative uses `CompleteSpace`,
`TopologicalSpace.SeparableSpace` and the negation of `FiniteDimensional ℝ M`. A complex
Banach space can be viewed over the reals with the same norm and topology. The subsets are
`Set M` with `Set.Infinite`, `IsConnected` and, for the original subset, `IsGδ`.
The subset `H` is strictly contained in the original subset, which also contains `p`.
A limit point is an accumulation point of `H` in the ambient space, expressed by
`AccPt p (Filter.principal H)` using the punctured neighborhood filter.

Not stated here: The comments' characterization by complete metrizability and separability,
their Polish-space reformulation and suggested duplicate, and the partial answer's discussion
of local path connectedness and basic neighborhoods.
-/

namespace OMA.S_mo_33928

theorem main :
    ∀ (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M],
      (((∃ n : ℕ, Nonempty (M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∨
          (¬ FiniteDimensional ℝ M ∧ TopologicalSpace.SeparableSpace M ∧ CompleteSpace M)) →
        ∀ S : Set M, ((S.Infinite ∧ IsConnected S ∧ IsGδ S) →
          ∃ (H : Set M) (p : M), H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧
            p ∈ S ∧ ¬ AccPt p (Filter.principal H))) := by
  sorry

end OMA.S_mo_33928
