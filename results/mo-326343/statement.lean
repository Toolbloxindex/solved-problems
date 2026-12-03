import Mathlib

/-!
# Locally closed image of an injective curve morphism

Source: https://mathoverflow.net/questions/326343 (user137493, 2019-03-25; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a connected scheme with a finite type morphism of relative dimension one to
$\mathrm{Spec}\,\mathbb{C}$, and let $f$ be a $\mathbb{C}$-morphism from $X$ to the projective
plane that is injective on the underlying topological spaces. Is it true that $f(X)$ is a locally closed subset of $\mathbb{P}^2$?

Conventions: Schemes are taken in the universe of Mathlib's $\mathbb{C}$. Finite type is
locally of finite type and quasi-compact. The base has one point, so relative dimension one
is expressed by topological Krull dimension one of $X$. The projective plane is Mathlib's
`Proj` of the polynomial ring in the three variables indexed by `Fin 3`, with its
$\mathbb{N}$-grading by total degree. Its structure morphism is induced by the constant
polynomials in degree zero. A $\mathbb{C}$-morphism commutes with the structure morphisms.
Injectivity and image use the underlying functions on all scheme points, and locally closed
means the intersection of an open set and a closed set in the Zariski topology.

Not stated here: Chevalley's constructibility statement, the suggested topological embedding
and finiteness of the omitted points, the assertion about the topology on closed points, and
the comment about dropping injectivity.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

namespace OMA.S_mo_326343

/-- The projective plane over the complex numbers, with the total-degree grading. -/
def projectivePlane : Scheme :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ)

/-- The structure morphism of the projective plane over the complex numbers. -/
def projectivePlaneToSpec : projectivePlane ⟶ Spec (.of ℂ) :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 0)))

theorem main :
    ∀ (X : Scheme) [ConnectedSpace X] (π : X ⟶ Spec (.of ℂ))
      [LocallyOfFiniteType π] [QuasiCompact π] (_ : topologicalKrullDim X = 1)
      (f : X ⟶ projectivePlane) (_ : f ≫ projectivePlaneToSpec = π),
      (Function.Injective f → IsLocallyClosed (Set.range f)) := by
  sorry

end OMA.S_mo_326343
