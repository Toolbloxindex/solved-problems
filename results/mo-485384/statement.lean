import Mathlib

/-!
# Simple unital Banach algebras with norm-dense bimodule maps into their duals

Source: https://mathoverflow.net/questions/485384 (Onur Oktay, 2025-01-05; CC BY-SA).
Credit: @Toolbloxindex

Let $A$ be a simple, unital Banach algebra. “Suppose there exists an injective continuous bimodule map $D:A\to A^*$ with dense range. Must $A$ be finite dimensional?”

Conventions: The scalar field is real or complex, expressed by Mathlib's `RCLike`.
`NormedRing`, `NormedAlgebra` and `CompleteSpace` give a unital Banach algebra
with a submultiplicative norm. `IsSimpleRing` means the algebra is nonzero and
has only the zero and whole two-sided ideals. `StrongDual` is the continuous
scalar-valued dual with the operator norm. A continuous bimodule map is a
continuous linear map satisfying the two action identities, evaluated at each
$x\in A$ with $(a f)(x)=f(xa)$ and $(f a)(x)=f(ax)$. `DenseRange` uses the
operator-norm topology of the dual. `FiniteDimensional` is over the base field.

Not stated here: The surjective case in the footnote, the observations about
tracial functionals and commutators, and the comment about weighted group algebras.
-/

namespace OMA.S_mo_485384

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A]
      [CompleteSpace A] [IsSimpleRing A],
      ((∃ D : A →L[𝕜] StrongDual 𝕜 A,
        Function.Injective D ∧ DenseRange D ∧
          ∀ a b x : A, (D b (x * a) = D (a * b) x) ∧ (D (a * b) x = D a (b * x))) →
        FiniteDimensional 𝕜 A) := by
  sorry

end OMA.S_mo_485384
