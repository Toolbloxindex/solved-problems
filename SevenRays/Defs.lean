module

/-!
# Bound-Five Continued Fractions on the Exponent-43 and Exponent-45 Powers-of-Seven Rays

Public definitions for the continued-fraction witnesses of shape S1 on the infinite
rays `7^(43 * 2^j)` and `7^(45 * 2^j)` (Zenodo DOI 10.5281/zenodo.24867026).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SevenRays

/-- Every partial quotient lies in `{1, 2, 3, 4, 5}`. -/
def Digits (w : List Nat) : Prop := ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5

/-- Quotient/remainder Euclid, in the ordinary canonical convention. -/
def euclid (q a : Nat) : List Nat :=
  if _ha : a = 0 then [] else q / a :: euclid a (q % a)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _ha)

/-- The two endpoints are explicit in this presentation of the word, so it
has length at least two and both endpoints lie in `{2, 3, 4}` (shape S1). -/
def S1 (w : List Nat) : Prop :=
  ∃ f x : Nat, ∃ m : List Nat,
    w = f :: (m ++ [x]) ∧ 2 ≤ f ∧ f ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 ∧ Digits m

/-- Existence of a reduced fraction `a / q` in `(0, 1)` whose canonical continued
fraction has shape S1. -/
def Witness (q : Nat) : Prop :=
  ∃ a : Nat, 0 < a ∧ a < q ∧ a.gcd q = 1 ∧ S1 (euclid q a)

/-- Explicit length-100 S1 continued-fraction seed for denominator `7 ^ 43`. -/
def seed43 : List Nat :=
  [3, 5, 1, 1, 2, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1, 1, 1, 5, 2, 1, 1, 3,
   1, 1, 3, 1, 3, 1, 1, 2, 1, 2, 5, 1, 5, 1, 1, 1, 4, 5, 2, 5, 1, 2,
   4, 5, 1, 1, 1, 4, 2, 4, 3, 1, 1, 1, 4, 1, 1, 2, 1, 1, 1, 4, 1, 5,
   2, 2, 4, 1, 1, 2, 1, 1, 1, 2, 4, 1, 2, 2, 2, 2, 1, 1, 4, 2, 5, 1,
   1, 3, 3, 3, 4, 1, 1, 1, 1, 3, 4, 3]

/-- Explicit length-109 S1 continued-fraction seed for denominator `7 ^ 45`. -/
def seed45 : List Nat :=
  [4, 1, 3, 2, 2, 1, 1, 3, 1, 2, 1, 1, 2, 1, 1, 5, 3, 1, 1, 2, 2, 4,
   2, 2, 2, 1, 1, 3, 5, 1, 1, 2, 1, 1, 2, 1, 3, 1, 1, 2, 2, 3, 1, 4,
   1, 4, 4, 1, 4, 4, 2, 1, 2, 1, 5, 5, 1, 1, 1, 2, 2, 1, 5, 1, 1, 2,
   2, 1, 2, 2, 1, 2, 1, 1, 1, 1, 3, 3, 1, 4, 3, 2, 1, 2, 3, 5, 1, 1,
   2, 1, 1, 1, 5, 4, 1, 1, 1, 3, 1, 5, 1, 2, 1, 3, 1, 1, 1, 1, 3]

end SevenRays
