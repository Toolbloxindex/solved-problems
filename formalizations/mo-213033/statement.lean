import Mathlib

/-!
# An elliptic curve with trivial points over extensions unramified outside 7 and infinity

Source: https://mathoverflow.net/questions/213033 (Pablo, 2015-08-04; CC BY-SA).
Credit: @Toolbloxindex

“Is there an elliptic curve $E/\mathbb{Q}$ such that $E(K)$ is trivial for every finite extension $K/\mathbb{Q}$ with discriminant a power of $7$ ?” The proposition asserts that a single elliptic curve over the rationals has only the point at infinity over every such extension.

Conventions: An elliptic curve over ℚ is a Mathlib `WeierstrassCurve ℚ` satisfying `IsElliptic`. Each finite extension is a field `K` with an ℚ-algebra structure and a `NumberField` instance. The absolute value of the signed integer `NumberField.discr K` must be `7 ^ n` for some `n : ℕ`, including `n = 0`. Taking the absolute value allows ramification at infinity as in the source title. The points are Mathlib's `Affine.Point` of the base-changed curve in its affine model. This type includes the point at infinity, so its being a subsingleton expresses triviality.

Not stated here: nothing.
-/

namespace OMA.S_mo_213033

universe u

theorem main :
    ∃ E : WeierstrassCurve ℚ,
      E.IsElliptic ∧
        ∀ (K : Type u) [Field K] [Algebra ℚ K] [NumberField K],
          ((∃ n : ℕ, (NumberField.discr K).natAbs = 7 ^ n) →
            Subsingleton (E.baseChange K).toAffine.Point) := by
  sorry

end OMA.S_mo_213033
