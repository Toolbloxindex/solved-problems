import Mathlib

/-!
# Bounding normalized injective holomorphic maps on $\mathbb{C}^n$

Source: https://mathoverflow.net/questions/331719 (Better2BLucky, 2019-05-16; CC BY-SA).
Credit: @Toolbloxindex

In each positive complex dimension, $Aut_0^I(\mathbb{C}^n)$ consists of holomorphic
automorphisms fixing zero with identity derivative there. For each injective entire map
$F$ with the same normalization, the question asks the following. Let $D>0, \epsilon >0$, then there exists a $\phi \in Aut_0^I(\mathbb{C}^n)$ s.t. $\sup_{||x|| = D} ||F\circ \phi (x)|| < D + \epsilon$

Conventions: $n$ ranges over positive naturals, and $\mathbb{C}^n$ is
`EuclideanSpace ℂ (Fin n)` with its Euclidean norm. Holomorphic on the entire space
means `Differentiable ℂ`. An automorphism is an `Equiv` whose forward and inverse
maps are holomorphic. The identity derivative at zero is expressed by `HasFDerivAt`
with `ContinuousLinearMap.id`. The two positive parameters are real. The supremum
is the real `sSup` of the image of the sphere centered at zero under the norm of
the composition, with the automorphism applied first.

Not stated here: nothing.
-/

namespace OMA.S_mo_331719

/-- Complex coordinate space of dimension `n` with its Euclidean norm. -/
abbrev ComplexEuclidean (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Entire automorphisms of complex coordinate space that fix zero and have identity derivative there. -/
def normalizedHolomorphicAutomorphisms (n : ℕ) :
    Set (ComplexEuclidean n ≃ ComplexEuclidean n) :=
  {φ | Differentiable ℂ φ ∧ Differentiable ℂ φ.symm ∧
    φ 0 = 0 ∧ HasFDerivAt φ (ContinuousLinearMap.id ℂ (ComplexEuclidean n)) 0}

theorem main :
    ∀ n : ℕ, (0 < n →
      ∀ F : ComplexEuclidean n → ComplexEuclidean n,
        ((Function.Injective F ∧ Differentiable ℂ F ∧ F 0 = 0 ∧
          HasFDerivAt F (ContinuousLinearMap.id ℂ (ComplexEuclidean n)) 0) →
          ∀ D ε : ℝ, ((0 < D ∧ 0 < ε) →
            ∃ φ ∈ normalizedHolomorphicAutomorphisms n,
              sSup ((fun x => ‖F (φ x)‖) '' Metric.sphere (0 : ComplexEuclidean n) D)
                < D + ε))) := by
  sorry

end OMA.S_mo_331719
