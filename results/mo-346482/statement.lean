import Mathlib

/-!
# Homomorphism of composition to additive structure

Source: https://mathoverflow.net/questions/346482 (AB_IM, 2019-11-20; CC BY-SA).
Credit: @Toolbloxindex

The question asks for the existence of a continuous surjective group homomorphism
from the self-homeomorphism group to at least one of the two kinds of additive
target. The source asks “Is there a surjective continuous group homomorphism from $\operatorname{Homeo}(\mathbb{R}^d)$ onto any $L^p$ (for some $1\leq p< \infty$) or onto $G$?”

Conventions: The implicit dimension is an outer parameter `d : ℕ`, including
zero, and `EuclideanSpace ℝ (Fin d)` carries the real Euclidean norm and topology.
Mathlib's self-homeomorphisms have multiplication given by composition
`(f * g)(x) = f (g x)`. Their topology is induced by the forgetful map to
Mathlib's `ContinuousMap`, which has the compact-open topology. The target
`G` is this same continuous-map space with pointwise addition. The exponent is
represented in `ENNReal` with `1 ≤ p` and `p < ⊤`, so its allowed values are
exactly the finite real exponents in the question. The other target is
Mathlib's Bochner `MeasureTheory.Lp` for Lebesgue volume on the Euclidean
domain, with almost-everywhere equality, pointwise addition of representatives,
and its norm topology for the allowed exponents. The `Multiplicative` tag
makes the additive laws available to `ContinuousMonoidHom` while retaining the
target topologies. Both the domain and codomains are groups, so this is a
continuous group homomorphism. The disjunction is inclusive.

Not stated here: The related semigroup question, the reverse-direction maps
mentioned in a comment, the suggested perfectness of the orientation-preserving
subgroup, and the dimension-one comment about abelianization.
-/

namespace OMA.S_mo_346482

/-- Real Euclidean space with coordinates indexed by `Fin d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The compact-open topology on self-homeomorphisms, induced from continuous maps. -/
local instance homeomorphTopology (d : ℕ) :
    TopologicalSpace (Euclidean d ≃ₜ Euclidean d) :=
  TopologicalSpace.induced
    (fun h => (⟨h, h.continuous_toFun⟩ : C(Euclidean d, Euclidean d))) inferInstance

/-- Lebesgue-Bochner Lp with values in the same Euclidean space as the domain. -/
abbrev LebesgueLp (d : ℕ) (p : ENNReal) : Type :=
  MeasureTheory.Lp (Euclidean d) p
    (MeasureTheory.volume : MeasureTheory.Measure (Euclidean d))

theorem main :
    ∀ d : ℕ,
      (∃ p : {p : ENNReal // 1 ≤ p ∧ p < ⊤},
        letI : Fact (1 ≤ (p : ENNReal)) := ⟨p.property.1⟩
        ∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative (LebesgueLp d p.val),
          Function.Surjective f) ∨
      (∃ f : (Euclidean d ≃ₜ Euclidean d) →ₜ* Multiplicative C(Euclidean d, Euclidean d),
        Function.Surjective f) := by
  sorry

end OMA.S_mo_346482
