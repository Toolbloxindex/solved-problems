import Mathlib

/-!
Source: https://mathoverflow.net/questions/258314 (joaopa, 2016).
The question asks about transcendence of the sum of the powers with exponents 2^n for an algebraic p-adic input of norm less than one.
-/

namespace OMA.S_mo_258314

def claim : Prop :=
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (a : PadicComplex p),
      (IsAlgebraic ℚ a → (‖a‖ < 1 → Transcendental ℚ (∑' n : ℕ, a ^ ((2 : ℕ) ^ n))))

end OMA.S_mo_258314
