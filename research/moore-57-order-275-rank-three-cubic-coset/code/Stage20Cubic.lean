-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage20

abbrev F := Fin 5

def chart (a p l s : F) : F := s * (l + s * (p + s * a))

def differenceSquare (a p l s : F) : F :=
  let d := chart a p l (s + 1) - chart a p l s
  d * d

/-- The sum of the five squared first differences depends only on the cubic term. -/
theorem derivative_square_moment : ∀ a p l : F,
    differenceSquare a p l 0 + differenceSquare a p l 1 + differenceSquare a p l 2 +
      differenceSquare a p l 3 + differenceSquare a p l 4 = a*a := by decide

/-- A zero diagonal entry in a symmetric rank-one form forces its column to vanish. -/
theorem zero_column_from_minor : ∀ h u : F, 0*h - u*u = 0 → u = 0 := by decide

/-- The ordinary Fourier second-order term combines with the two leaf shifts. -/
theorem second_order_factor : ∀ r w : F,
    3*r - 6*w = 3*2*(3*r - w) := by decide

/-- A nonzero change of stabilized index forces a zero mixed-row moment. -/
theorem selected_mixed_moment : ∀ d i x : F, d ≠ i → 2*d*x = 2*i*x → x = 0 := by decide

#print axioms derivative_square_moment
#print axioms zero_column_from_minor
#print axioms second_order_factor
#print axioms selected_mixed_moment

end Moore57Stage20
