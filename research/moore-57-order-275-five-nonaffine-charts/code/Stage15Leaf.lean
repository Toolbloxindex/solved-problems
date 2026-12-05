-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage15

def squares : List (Fin 11) := [1, 3, 4, 5, 9]

def endpoints (e : Nat) (negative : Bool) (u : Fin 11) : List (Fin 11) :=
  squares.map fun q => q * u + (if negative then -1 else 1) * q ^ (6 - e)

/-- The projection of a mixed label avoiding the zero fiber has this square count. -/
theorem square_table : ∀ e : Fin 5, ∀ negative : Bool, ∀ u : Fin 11,
    2 ≤ e.val → 0 ∉ endpoints e.val negative u →
    (endpoints e.val negative u).countP squares.contains =
      (if u = 0 then if negative then 0 else 5 else if negative then 3 else 2) := by
  decide

theorem square_tally (p zPlus zMinus : Int)
    (h : 2 * p + 3 * (10 - p) + 3 * (zPlus - zMinus) = 25) :
    p % 3 = 2 := by omega

def pairCount (a x : Fin 5) : Nat := (if a = x then 1 else 0) + (if -a = x then 1 else 0)

theorem inverse_pair_offsets : ∀ a b : Fin 5,
    (∀ x : Fin 5, pairCount a x = pairCount b x) → b = a ∨ b = -a := by decide

theorem harmonic_translation : ∀ k : Fin 11, 8 * k = 4 → k = 6 := by decide

#print axioms square_table
#print axioms square_tally
#print axioms inverse_pair_offsets
#print axioms harmonic_translation

end Moore57Stage15
