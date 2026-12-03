import Mathlib

/-!
# Inequality for the global dimension

Source: https://mathoverflow.net/questions/297110 (Mare, 2018-04-05; CC BY-SA).
Credit: @Toolbloxindex

Let $A$ be a finite dimensional algebra with finite global dimension g and Loewy length l and dimension of the Jacobson radical being r. Do we have $g \leq r-(l-2)$ ?

Conventions: The base field is arbitrary. The algebra is associative and unital and may be noncommutative. Finite dimensionality is `Module.Finite`. The finite global dimension is the least natural uniform projective-dimension bound for left modules in `ModuleCat`, including dimension zero for the zero algebra. The Loewy length is the least natural exponent for which the corresponding ideal power of `Ring.jacobson A` is zero, with the zeroth power the unit ideal. The radical dimension is `Module.finrank` over the base field after restricting scalars. The inequality is evaluated in the integers.

Not stated here: The cited bound for monomial algebras and the comment's bound and question in terms of the dimension of the whole algebra.
-/

namespace OMA.S_mo_297110

universe uK uA uM

theorem main :
    ∀ (K : Type uK) [Field K] (A : Type uA) [Ring A] [Algebra K A]
      [Module.Finite K A] (g l : ℕ),
      (IsLeast {n : ℕ | ∀ M : ModuleCat.{max uA uM} A,
        CategoryTheory.HasProjectiveDimensionLE M n} g →
      (IsLeast {n : ℕ | (Ring.jacobson A ^ n : Ideal A) = ⊥} l →
      (g : ℤ) ≤ (Module.finrank K ((Ring.jacobson A).restrictScalars K) : ℤ) -
        ((l : ℤ) - 2))) := by
  sorry

end OMA.S_mo_297110
