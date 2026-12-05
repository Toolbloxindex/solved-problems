-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage17

def sq (x : Fin 5) : Fin 5 := x * x

/-- All ten unordered differences are represented by steps one and two. -/
theorem derivative_squares :
    ∀ a b c d e : Fin 5,
      sq (b-a) + sq (c-b) + sq (d-c) + sq (e-d) + sq (a-e) +
      sq (c-a) + sq (d-b) + sq (e-c) + sq (a-d) + sq (b-e) =
        -(sq (a+b+c+d+e)) := by
  decide

theorem one_nonzero_square : ∀ a : Fin 5, a ≠ 0 → sq a ≠ 0 := by
  decide

theorem three_nonzero_squares :
    ∀ a b c : Fin 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → sq a + sq b + sq c ≠ 0 := by
  decide

/-- The order-two determinant of the leaf and the special stabilized row. -/
theorem second_order_determinant :
    ∀ d q : Fin 5, d ≠ 0 →
      sq d * (4 * sq d + q) - (-1) = sq d * q := by
  decide

#print axioms derivative_squares
#print axioms one_nonzero_square
#print axioms three_nonzero_squares
#print axioms second_order_determinant

end Moore57Stage17
