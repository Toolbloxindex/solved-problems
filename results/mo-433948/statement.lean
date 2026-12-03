import Mathlib

/-!
# Degree bounds for graph automorphism invariants

Source: https://mathoverflow.net/questions/433948 (Rybin Dmitry, 2022-11-05; CC BY-SA).
Credit: @Toolbloxindex

“Question: Is there an upper bound on degrees of generators in terms of $n$?”
For every number of vertices, there is a uniform bound such that the invariant ring
of every finite simple graph on that many vertices has a finite set of algebra
generators whose total degrees are at most the bound.

Conventions: The vertex count and the degree bound are natural numbers, including zero.
The source's labels $1,\ldots,n$ are relabelled by `Fin n` starting at zero.
Graphs are Mathlib `SimpleGraph`s, and automorphisms are graph isomorphisms from a
graph to itself. They act by `MvPolynomial.rename` on multivariate polynomials
over `ℂ`. The invariant ring is the complex subalgebra fixed by every graph
automorphism. Degree means `MvPolynomial.totalDegree`, which is zero for the zero
polynomial. A `Finset` represents the generators, and `Algebra.adjoin` takes their
generated complex subalgebra.

Not stated here: Noether's finite generation theorem on its own, the elementary
symmetric generators for complete graphs, the general permutation-group bound
and Vandermonde example, or the description by a quadratic polynomial.
The comments also discuss computational observations, a conjectural bound of
$n$ with an equality criterion, and a connection to equivariant tensor layers.
-/

namespace OMA.S_mo_433948

/-- The complex polynomial subalgebra fixed by all automorphisms of the graph. -/
noncomputable def invariantSubalgebra {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  ⨅ σ : SimpleGraph.Iso G G,
    AlgHom.equalizer (MvPolynomial.rename (fun i => σ i))
      (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ))

theorem main :
    ∀ n : ℕ, ∃ d : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ generators : Finset (MvPolynomial (Fin n) ℂ),
        (∀ p ∈ generators, p.totalDegree ≤ d) ∧
          Algebra.adjoin ℂ (generators : Set (MvPolynomial (Fin n) ℂ)) =
            invariantSubalgebra G := by
  sorry

end OMA.S_mo_433948
